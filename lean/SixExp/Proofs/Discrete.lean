-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SixExp.Proofs.Harmonic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete harmonic fluctuations

We first count in two coordinates with all other coordinates fixed. We then
use the conditional variance in just the first coordinate. Both estimates
are summed over genuine fibers of the original finite set.
-/

public section

namespace SixExp
open Finset
open scoped BigOperators

private theorem sum_blocks {α β : Type*} [DecidableEq β] (G : Finset α) (key : α → β)
    (f g : α → ℝ)
    (hb : ∀ x ∈ G, ∑ y ∈ G with key y = key x, f y ≤ ∑ y ∈ G with key y = key x, g y) :
    ∑ x ∈ G, f x ≤ ∑ x ∈ G, g x := by
  have hm : ∀ x ∈ G, key x ∈ G.image key := fun x hx ↦ mem_image_of_mem key hx
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hb x hx

private theorem initial_image {α : Type*} (F : Finset α) (f : α → ℕ)
    (hi : Set.InjOn f ↑F) (hd : ∀ x ∈ F, ∀ r ≤ f x, ∃ y ∈ F, f y = r) :
    F.image f = range F.card := by
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x,hx,hm⟩ := exists_max_image F f h
  have hrow : F.image f = range (f x+1) := by
    ext r
    rw [mem_range, Nat.lt_succ_iff, mem_image]
    exact ⟨fun ⟨y,hy,hyr⟩ ↦ hyr ▸ hm y hy, hd x hx r⟩
  have hcard := congrArg Finset.card hrow
  rw [card_image_of_injOn hi, card_range] at hcard
  rw [hcard,hrow]

private abbrev Site (α : Type*) (m : ℕ) := α × (Fin m → ℕ)
variable {α : Type*} {m : ℕ}

private def put (x : Site α m) (i : Fin m) (v : ℕ) : Site α m :=
  (x.1, Function.update x.2 i v)

private theorem put_le (x : Site α m) (i : Fin m) {v : ℕ} (hv : v ≤ x.2 i) :
    (put x i v).2 ≤ x.2 := by
  intro k
  by_cases hk : k = i
  · simpa [put,hk]
  · simp [put,hk]

private theorem put_same (x : Site α m) (i : Fin m) (v w : ℕ) :
    put (put x i v) i w = put x i w := by simp [put]

private theorem put_other (x : Site α m) {i j : Fin m} (hne : i ≠ j) (v w : ℕ) :
    put (put x i v) j w = put (put x j w) i v := by
  simp only [put, Function.update_comm hne]

private theorem recover (x : Site α m) (i : Fin m) :
    put (put x i 0) i (x.2 i) = x := by simp [put]

private def pairKey (i j : Fin m) (x : Site α m) : Site α m := put (put x i 0) j 0

private theorem keep_i (x : Site α m) {i j : Fin m} (_hne : i ≠ j) (v : ℕ) :
    pairKey i j (put x i v) = pairKey i j x := by
  simp only [pairKey, put_same]

private theorem keep_j (x : Site α m) {i j : Fin m} (hne : i ≠ j) (v : ℕ) :
    pairKey i j (put x j v) = pairKey i j x := by
  rw [pairKey, put_other x hne.symm, put_same]
  rfl

private theorem pair_recover (x : Site α m) (i j : Fin m) (hne : i ≠ j) :
    put (put (pairKey i j x) j (x.2 j)) i (x.2 i) = x := by
  have he : (put x i 0).2 j = x.2 j := by simp [put,hne.symm]
  rw [pairKey, ← he, recover, recover]

variable [DecidableEq α]

private theorem pair_initial (G : Finset (Site α m)) (i j : Fin m) (hne : i ≠ j)
    (hd : ∀ g ∈ G, ∀ e : Fin m → ℕ, e ≤ g.2 → (g.1,e) ∈ G)
    (x : Site α m) (k : ℕ) :
    let F := G.filter fun y ↦ pairKey i j y = pairKey i j x
    let R := F.filter fun y ↦ y.2 j = k
    R.image (fun y ↦ y.2 i) = range R.card := by
  dsimp only
  apply initial_image
  · intro a ha b hb hab
    obtain ⟨ha,haj⟩ := mem_filter.mp ha
    obtain ⟨hb,hbj⟩ := mem_filter.mp hb
    have hkey := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    calc
      a = put (put (pairKey i j a) j (a.2 j)) i (a.2 i) := (pair_recover a i j hne).symm
      _ = put (put (pairKey i j b) j (b.2 j)) i (b.2 i) := by rw [hkey,haj,hbj,show a.2 i = b.2 i from hab]
      _ = b := pair_recover b i j hne
  · intro a ha r hr
    obtain ⟨ha,haj⟩ := mem_filter.mp ha
    obtain ⟨ha,hkey⟩ := mem_filter.mp ha
    exact ⟨put a i r, mem_filter.mpr ⟨mem_filter.mpr ⟨hd a ha _ (put_le a i hr),
      (keep_i a hne r).trans hkey⟩, by simpa [put,hne.symm] using haj⟩,by simp [put]⟩

private theorem initial_sum {β : Type*} (F : Finset β) (f : β → ℕ)
    (h : F.image f = range F.card) (φ : ℕ → ℝ) :
    ∑ x ∈ F, φ (f x) = ∑ k ∈ range F.card, φ k := by
  have hinj : Set.InjOn f ↑F := card_image_iff.mp (by rw [h,card_range])
  rw [← h, sum_image hinj]

private theorem transfer_mean {p K C : ℕ} (hp : 2 ≤ p) (n : ℕ → ℕ)
    (hn : ∀ k ≤ K, 1 ≤ n k)
    (ht : ∀ t ≤ K, ∀ r ≤ t, (∀ a, r / p^a % p ≤ t / p^a % p) →
      1 + C * (t-r) ≤ n r) :
    (C:ℝ) * K / 32 ≤ (∑ k ∈ range (K+1), ∑ a ∈ range (n k), (a:ℝ)) /
      ∑ k ∈ range (K+1), (n k:ℝ) := by
  by_cases hK : 2 ≤ K
  · obtain ⟨ha,hb,hc,hd⟩ := thm3_2_leading_digit_proved hp hK
    apply thm3_2_fiber_mean_proved (Nat.cast_nonneg _) n hn _ ha _ hc
    · intro r hr
      have h := ht _ ha r hr (hd r hr)
      rw [← Nat.cast_sub hr]
      exact_mod_cast h
    · omega
  rcases (by omega : K = 0 ∨ K = 1) with rfl | rfl
  · simp only [Nat.cast_zero, mul_zero, zero_div]; positivity
  have h0 : 1 + C ≤ n 0 := by simpa using ht 1 le_rfl 0 (by decide) (by simp)
  have hr := thm3_2_fiber_mean_one_proved (Nat.cast_nonneg (α := ℝ) C) n
    (by exact_mod_cast h0) (hn 1 le_rfl)
  exact le_trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]) hr

private theorem pair_sum (G : Finset (Site α m)) (i j : Fin m) (hne : i ≠ j)
    {p C : ℕ} (hp : 2 ≤ p)
    (hd : ∀ g ∈ G, ∀ e : Fin m → ℕ, e ≤ g.2 → (g.1,e) ∈ G)
    (ht : ∀ g ∈ G, ∀ r, (∀ k, r / p^k % p ≤ g.2 j / p^k % p) →
      put (put g j r) i (g.2 i + C * (g.2 j - r)) ∈ G) :
    ∑ g ∈ G, ((C:ℝ) * g.2 j / 32) ≤ ∑ g ∈ G, (g.2 i:ℝ) := by
  apply sum_blocks G (pairKey i j)
  intro x hx
  let F := G.filter fun y ↦ pairKey i j y = pairKey i j x
  have hf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨z,hz,hm⟩ := exists_max_image F (fun y ↦ y.2 j) hf
  let K := z.2 j
  let R := fun k : ℕ ↦ F.filter fun y ↦ y.2 j = k
  let n := fun k ↦ (R k).card
  have hi (k) : (R k).image (fun y ↦ y.2 i) = range (n k) :=
    pair_initial G i j hne hd x k
  have hk (k : ℕ) (h : k ≤ K) : put z j k ∈ R k := by
    obtain ⟨hzg,hzk⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd z hzg _ (put_le z j h),
      (keep_j z hne k).trans hzk⟩, by simp [put]⟩
  have hn : ∀ k ≤ K, 1 ≤ n k := fun k h ↦ card_pos.mpr ⟨_,hk k h⟩
  have lower : ∀ t ≤ K, ∀ r ≤ t, (∀ a, r / p^a % p ≤ t / p^a % p) →
      1 + C * (t-r) ≤ n r := by
    intro t htK r _ hdig
    let w := put z j t
    obtain ⟨hw,hwj⟩ := mem_filter.mp (hk t htK)
    obtain ⟨hwg,hwk⟩ := mem_filter.mp hw
    let a := w.2 i + C * (w.2 j - r)
    have hg : put (put w j r) i a ∈ G :=
      ht w hwg r (by change ∀ k, _ ≤ (put z j t).2 j / p^k % p; simpa [put] using hdig)
    have hr : put (put w j r) i a ∈ R r := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg, ?_⟩, by simp [put,hne.symm]⟩
      rw [keep_i _ hne, keep_j _ hne]
      exact hwk
    have ha : a ∈ range (n r) := by
      rw [← hi]
      exact mem_image.mpr ⟨_,hr,by simp [put]⟩
    have hb := mem_range.mp ha
    have hw' : w.2 j = t := hwj
    dsimp only [a] at hb
    rw [hw'] at hb
    omega
  have hs := transfer_mean (C := C) hp n hn lower
  have hmap : ∀ g ∈ F, g.2 j ∈ range (K+1) :=
    fun y hy ↦ mem_range.mpr (Nat.lt_succ_of_le (hm y hy))
  have hden : ∑ k ∈ range (K+1), (n k:ℝ) = (F.card:ℝ) := by
    simpa [n,R] using sum_fiberwise_of_maps_to hmap (fun _ ↦ (1:ℝ))
  have hnum : ∑ k ∈ range (K+1), ∑ a ∈ range (n k), (a:ℝ) = ∑ y ∈ F, (y.2 i:ℝ) := by
    rw [← sum_fiberwise_of_maps_to hmap (fun y ↦ (y.2 i:ℝ))]
    exact sum_congr rfl fun k _ ↦ (initial_sum (R k) _ (hi k) (fun a ↦ (a:ℝ))).symm
  rw [hden,hnum, le_div_iff₀ (by exact_mod_cast hf.card_pos)] at hs
  refine le_trans (sum_le_sum (s := F) (g := fun _ ↦ (C:ℝ)*K/32) ?_) ?_
  · intro g hg
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hm g hg)) (Nat.cast_nonneg _)) (by norm_num)
  · rw [sum_const, nsmul_eq_mul,mul_comm]
    exact hs

/-- A uniform interval estimate in a form that can be added over different fibers.
The parameter `t` will be the global mean mass in the first coordinate. -/
private theorem interval_variance (n : ℕ) (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (b t : ℝ) :
    ∑ a ∈ range n, (2*t*(c*a) - t^2) ≤ ∑ a ∈ range n, 3*(c*a-b)^2 := by
  have he (a : ℕ) : 3*(c*a-b)^2 = 3*c^2*((a:ℝ)-b/c)^2 := by field_simp
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, harm_sum_range_cast,
    sum_const,card_range,nsmul_eq_mul,← mul_sum,harm_sum_range_sq_sub]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let m := c*((n:ℝ)-1)/2
  have key : 0 ≤ (n:ℝ) * ((t-m)^2 + 3*(b-m)^2 + c^2*((n:ℝ)-1)/2) := by
    have : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr hn'
    positivity
  have clear : 3*c^2 * ((n:ℝ) * (n-1) * (2*n-1) / 6 - b/c*n*(n-1) + n*(b/c)^2) =
      c^2 * n * (n-1) * (2*n-1) / 2 - 3*c*b*n*(n-1) + 3*n*b^2 := by
    field_simp
    ring
  rw [clear]
  dsimp [m] at key
  linarith only [key]

private theorem first_variance (G : Finset (Site α m)) (i : Fin m)
    (hd : ∀ g ∈ G, ∀ e : Fin m → ℕ, e ≤ g.2 → (g.1,e) ∈ G)
    (w : Fin m → ℝ) (hw : 0 < w i) (μ t : ℝ) :
    ∑ g ∈ G, (2*t*(w i * g.2 i) - t^2) ≤
      ∑ g ∈ G, 3*((∑ j, w j * g.2 j) - μ)^2 := by
  apply sum_blocks G (fun g ↦ put g i 0)
  intro x hx
  let F := G.filter fun g ↦ put g i 0 = put x i 0
  have hF : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hi : F.image (fun g ↦ g.2 i) = range F.card := by
    apply initial_image
    · intro a ha b hb hab
      have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      calc
        a = put (put a i 0) i (a.2 i) := (recover a i).symm
        _ = put (put b i 0) i (b.2 i) := by rw [he,show a.2 i = b.2 i from hab]
        _ = b := recover b i
    · intro a ha r hr
      obtain ⟨ha,hkey⟩ := mem_filter.mp ha
      exact ⟨put a i r, mem_filter.mpr ⟨hd a ha _ (put_le a i hr),
        (put_same a i r 0).trans hkey⟩,by simp [put]⟩
  let b := μ - ∑ j ∈ univ.erase i, w j * x.2 j
  have eq (g : Site α m) (hg : g ∈ F) : (∑ j, w j * g.2 j) - μ = w i * g.2 i - b := by
    have ho : ∑ j ∈ univ.erase i, w j * g.2 j = ∑ j ∈ univ.erase i, w j * x.2 j := by
      apply sum_congr rfl
      intro j hj
      have hey := congrArg (fun y : Site α m ↦ y.2 j) (mem_filter.mp hg).2
      rw [show g.2 j = x.2 j by simpa [put,(mem_erase.mp hj).1] using hey]
    rw [← sum_erase_add _ _ (mem_univ i), ho]
    dsimp [b]
    ring
  calc
    _ = ∑ a ∈ range F.card, (2*t*(w i*a) - t^2) :=
      initial_sum F _ hi (fun a ↦ 2*t*(w i*a) - t^2)
    _ ≤ ∑ a ∈ range F.card, 3*(w i*a-b)^2 := interval_variance _ hF.card_pos hw b t
    _ = _ := by
      rw [← initial_sum F _ hi (fun a ↦ 3*(w i*a-b)^2)]
      exact sum_congr rfl fun g hg ↦ by rw [eq g hg]

omit [DecidableEq α] in
private theorem fourth_upper {β : Type*} (G : Finset β) (hG : G.Nonempty)
    (Z : β → ℝ) (ν : ℝ) :
    let μ := (∑ g ∈ G, Z g) / G.card
    Real.sqrt ((∑ g ∈ G, (Z g - μ)^2) / G.card) ≤
      ((∑ g ∈ G, (Z g - ν)^4) / G.card) ^ (1/4:ℝ) := by
  intro μ
  have hp : 0 < (G.card:ℝ) := by exact_mod_cast hG.card_pos
  have hm : μ * G.card = ∑ g ∈ G, Z g := div_mul_cancel₀ _ hp.ne'
  have min : ∑ g ∈ G, (Z g - μ)^2 ≤ ∑ g ∈ G, (Z g - ν)^2 := by
    have ident (b : ℝ) : ∑ g ∈ G, (Z g - b)^2 =
        (∑ g ∈ G, (Z g)^2) - 2*b*(∑ g ∈ G, Z g) + G.card*b^2 := by
      simp_rw [show ∀ a : ℝ, (a-b)^2 = a^2 - 2*b*a + b^2 by intro a; ring]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [ident, ident, ← hm]
    linarith only [mul_nonneg hp.le (sq_nonneg (μ-ν))]
  have cs := sq_sum_le_card_mul_sum_sq (s := G) (f := fun g ↦ (Z g - ν)^2)
  simp only [← pow_mul, show 2*2=4 by decide] at cs
  have hs : ((∑ g ∈ G, (Z g - μ)^2) / G.card)^2 ≤ (∑ g ∈ G, (Z g - ν)^4) / G.card := by
    rw [div_pow,div_le_div_iff₀ (by positivity) hp]
    calc
      _ ≤ (∑ g ∈ G, (Z g - ν)^2)^2 * G.card := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right cs hp.le]
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/4))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

private theorem mean_variance (G : Finset (Site α m)) (hG : G.Nonempty) (i : Fin m)
    (hd : ∀ g ∈ G, ∀ e : Fin m → ℕ, e ≤ g.2 → (g.1,e) ∈ G)
    (w : Fin m → ℝ) (hw : 0 < w i) (μ : ℝ) :
    (∑ g ∈ G, w i * g.2 i) / G.card ≤ Real.sqrt 3 *
      Real.sqrt ((∑ g ∈ G, ((∑ j, w j * g.2 j) - μ)^2) / G.card) := by
  have hp : 0 < (G.card:ℝ) := by exact_mod_cast hG.card_pos
  let t := (∑ g ∈ G, w i * g.2 i) / G.card
  have ht : t * G.card = ∑ g ∈ G, w i * g.2 i := div_mul_cancel₀ _ hp.ne'
  have h := first_variance G i hd w hw μ t
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← ht, ← mul_sum] at h
  let v := (∑ g ∈ G, ((∑ j, w j * g.2 j) - μ)^2) / G.card
  have hv : 0 ≤ v := by unfold v; positivity
  have ht2 : t^2 ≤ 3*v := by
    unfold v
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [h]
  change t ≤ Real.sqrt 3 * Real.sqrt v
  have eq : (Real.sqrt 3 * Real.sqrt v)^2 = 3*v := by
    rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by norm_num)]
  exact le_of_sq_le_sq (ht2.trans_eq eq.symm) (by positivity)

private theorem mass_bound (G : Finset (Site α m)) (i : Fin m) (hi : (i:ℕ) = 0)
    {p : ℕ} (hp : 2 ≤ p) {D : ℝ} (hD : 0 < D)
    (hd : ∀ g ∈ G, ∀ e : Fin m → ℕ, e ≤ g.2 → (g.1,e) ∈ G)
    (ht : ∀ g ∈ G, ∀ j : Fin m, 1 ≤ (j : ℕ) → ∀ r : ℕ,
      (∀ k : ℕ, r / p ^ k % p ≤ g.2 j / p ^ k % p) →
      put (put g j r) i (g.2 i + ((j : ℕ) + 1) * p ^ (j : ℕ) * (g.2 j - r)) ∈ G) :
    let w := fun j : Fin m ↦ (p:ℝ)^((j:ℕ)+1) / D
    (∑ g ∈ G, ∑ j, w j * g.2 j) ≤
      (∑ k ∈ Icc 1 m, (1:ℝ)/k) * (32 * ∑ g ∈ G, w i * g.2 i) := by
  intro w
  have hsum : (∑ k ∈ Icc 1 m, (1:ℝ)/k) =
      ∑ j : Fin m, (1:ℝ)/((j:ℕ)+1:ℕ) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
      Fin.sum_univ_eq_sum_range (fun k ↦ (1:ℝ)/(k+1:ℕ))]
    simp [Nat.add_comm]
  rw [hsum,sum_mul,sum_comm]
  apply sum_le_sum
  intro j _
  by_cases hji : j = i
  · subst j
    have h : 0 ≤ ∑ g ∈ G, w i * g.2 i := by unfold w; positivity
    rw [hi]
    norm_num
    linarith
  have hj : 1 ≤ j.val := by
    by_contra! h
    exact hji (Fin.ext (by omega))
  have ps := pair_sum G i j (Ne.symm hji) hp hd (fun g hg ↦ ht g hg j hj)
  rw [← sum_div, ← mul_sum, div_le_iff₀ (by norm_num)] at ps
  push_cast at ps
  simp only [w, hi, ← mul_sum, pow_succ]
  have q : 0 < (((j:ℕ):ℝ)+1) := by positivity
  push_cast
  field_simp
  linarith only [ps]

theorem thm3_2_discrete_proof {α : Type*} [DecidableEq α] {m' p : ℕ} (hp : 2 ≤ p) {D₀ : ℝ}
    (hD : 0 < D₀) (G : Finset (α × (Fin m' → ℕ))) (hG : G.Nonempty)
    (hdown : ∀ g ∈ G, ∀ e : Fin m' → ℕ, e ≤ g.2 → (g.1, e) ∈ G)
    (htransfer : ∀ g ∈ G, ∀ i₀ j : Fin m', (i₀ : ℕ) = 0 → 1 ≤ (j : ℕ) → ∀ r : ℕ,
      (∀ k : ℕ, r / p ^ k % p ≤ g.2 j / p ^ k % p) →
      (g.1, Function.update (Function.update g.2 j r) i₀
        (g.2 i₀ + ((j : ℕ) + 1) * p ^ (j : ℕ) * (g.2 j - r))) ∈ G)
    (ν : ℝ) :
    let Z : α × (Fin m' → ℕ) → ℝ := fun g ↦ ∑ i : Fin m', (p : ℝ) ^ ((i : ℕ) + 1) * g.2 i / D₀
    let μ : ℝ := (∑ g ∈ G, Z g) / G.card
    let sd : ℝ := Real.sqrt ((∑ g ∈ G, (Z g - μ) ^ 2) / G.card)
    let h : ℝ := ∑ i ∈ Icc 1 m', (1 : ℝ) / i
    sd ≤ ((∑ g ∈ G, (Z g - ν) ^ 4) / G.card) ^ (1 / 4 : ℝ) ∧ μ / (32 * Real.sqrt 3 * h) ≤ sd := by
  intro Z μ sd h
  refine ⟨fourth_upper G hG Z ν, ?_⟩
  by_cases hm : m' = 0
  · have hz : h = 0 := by simp [h,hm]
    rw [hz,mul_zero,div_zero]
    exact Real.sqrt_nonneg _
  let i : Fin m' := ⟨0,by omega⟩
  let w := fun j : Fin m' ↦ (p:ℝ)^((j:ℕ)+1) / D₀
  have hpw : 0 < w i := by unfold w; positivity
  have hpG : 0 < (G.card:ℝ) := by exact_mod_cast hG.card_pos
  have hh : 0 < h := by
    apply sum_pos
    · intro k hk
      have hk1 := (mem_Icc.mp hk).1
      positivity
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have heq : Z = fun g ↦ ∑ j, w j * g.2 j := by
    funext g
    exact sum_congr rfl fun j _ ↦ (div_mul_eq_mul_div _ _ _).symm
  have hs := mass_bound G i rfl hp hD hdown
    (fun g hg j hj ↦ htransfer g hg i j rfl hj)
  have hv : (∑ g ∈ G, w i * g.2 i) / G.card ≤ Real.sqrt 3 * sd := by
    dsimp only [sd]
    conv_rhs => arg 2; arg 1; lhs; rw [heq]
    exact mean_variance G hG i hdown w hpw μ
  apply (div_le_iff₀ (by positivity)).mpr
  change (∑ g ∈ G, Z g) / G.card ≤ _
  rw [heq, div_le_iff₀ hpG]
  rw [div_le_iff₀ hpG] at hv
  change (∑ g ∈ G, ∑ j, w j * g.2 j) ≤ h * (32 * ∑ g ∈ G, w i * g.2 i) at hs
  linarith only [hs, mul_le_mul_of_nonneg_left hv hh.le]

end SixExp
