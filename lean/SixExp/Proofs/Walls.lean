-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SixExp.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Walls: Theorems 4 and 5 (Appendix A and §5)

Proofs of the rows `thm4_1_norm_product`, `thm4_1_telescoping`, `thm4_1_height_wall`,
`thm4_2_wire_gap`, `thm4_2_placewise`, `thm4_2_two_pow`, `thm4_2_taylor_wall` and
`thm5_probe_separator_iff` of `SixExp.Paper.Statements`, with identical binders and types.
-/

public section
namespace SixExp

/-- Theorem 4(1), the norm product: `2^{4t} M^{7t/6} Y^{-5t/6} ≤ Y^{-t/2}`. -/
theorem thm4_1_norm_product_proved {t M Y : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M)
    (hY : (16 * M) ^ (8 : ℝ) ≤ Y) :
    (2 : ℝ) ^ (4 * t) * M ^ (7 * t / 6) * Y ^ (-(5 * t / 6)) ≤ Y ^ (-(t / 2)) := by
  have hM0 : 0 < M := by linarith
  have h16M : 0 < 16 * M := by positivity
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos h16M _) hY
  have h2 : (2 : ℝ) ^ (4 * t) = (16 : ℝ) ^ t := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have h16 : (16 : ℝ) ^ t ≤ (16 : ℝ) ^ (8 * t / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hMle : M ^ (7 * t / 6) ≤ M ^ (8 * t / 3) :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hkey : (16 : ℝ) ^ (8 * t / 3) * M ^ (8 * t / 3) ≤ Y ^ (t / 3) := by
    rw [← Real.mul_rpow (by norm_num) hM0.le]
    have e : (16 * M) ^ (8 * t / 3) = ((16 * M) ^ (8 : ℝ)) ^ (t / 3) := by
      rw [← Real.rpow_mul h16M.le]; congr 1; ring
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h16M.le _) hY (by linarith)
  have hsplit : Y ^ (-(5 * t / 6)) = Y ^ (-(t / 2)) * (Y ^ (t / 3))⁻¹ := by
    rw [← Real.rpow_neg hY0.le, ← Real.rpow_add hY0]; congr 1; ring
  have hYt : 0 < Y ^ (t / 3) := Real.rpow_pos_of_pos hY0 _
  have hYt2 : 0 < Y ^ (-(t / 2)) := Real.rpow_pos_of_pos hY0 _
  have hA : (16 : ℝ) ^ t * M ^ (7 * t / 6) ≤ Y ^ (t / 3) :=
    calc (16 : ℝ) ^ t * M ^ (7 * t / 6) ≤ (16 : ℝ) ^ (8 * t / 3) * M ^ (8 * t / 3) :=
          mul_le_mul h16 hMle (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg (by norm_num) _)
      _ ≤ Y ^ (t / 3) := hkey
  rw [h2, hsplit]
  calc (16 : ℝ) ^ t * M ^ (7 * t / 6) * (Y ^ (-(t / 2)) * (Y ^ (t / 3))⁻¹)
      = Y ^ (-(t / 2)) * ((16 : ℝ) ^ t * M ^ (7 * t / 6) / Y ^ (t / 3)) := by ring
    _ ≤ Y ^ (-(t / 2)) * 1 := by
        gcongr
        exact (div_le_one hYt).2 hA
    _ = Y ^ (-(t / 2)) := mul_one _

/-- Theorem 4(1), the telescoping count: `⌊1/(6α)⌋ ≥ 1/(12α)` and `3α⌊1/(6α)⌋ ≤ 1/2`. -/
theorem thm4_1_telescoping_proved {α : ℝ} (hα : 0 < α) (hα6 : α ≤ 1 / 6) :
    1 / (12 * α) ≤ (⌊1 / (6 * α)⌋ : ℝ) ∧ 3 * α * (⌊1 / (6 * α)⌋ : ℝ) ≤ 1 / 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (6 * α) := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have h12 : 1 / (12 * α) = x / 2 := by rw [hx]; ring
  have h3 : 3 * α * x = 1 / 2 := by rw [hx]; field_simp; ring
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hfl2 : x - 1 < (⌊x⌋ : ℝ) := Int.sub_one_lt_floor x
  have hfl1 : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by
    have : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by simpa using hx1)
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [h12]
    rcases le_or_gt 2 x with h | h
    · linarith
    · linarith
  · have := mul_le_mul_of_nonneg_left hfl (by linarith : (0 : ℝ) ≤ 3 * α)
    linarith

set_option linter.unusedVariables false in
/-- Theorem 4(1), eq. (1.11): the height wall from Hadamard's bound. -/
theorem thm4_1_height_wall_proved {D d Y h t q α : ℝ} (hD : 0 < D) (hd : 0 < d) (hY : 1 < Y)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : q / (6 * α) ≤ t)
    (hdet : 1 ≤ (D * Real.exp h) ^ (D * d) * Y ^ (-(t * D * d / 4))) :
    q * Real.log Y / (24 * α) ≤ h + Real.log D := by
  have hDe : 0 < D * Real.exp h := mul_pos hD (Real.exp_pos h)
  have hY0 : 0 < Y := by linarith
  have hA := Real.rpow_pos_of_pos hDe (D * d)
  have hB := Real.rpow_pos_of_pos hY0 (-(t * D * d / 4))
  have hlog := Real.log_nonneg hdet
  rw [Real.log_mul hA.ne' hB.ne', Real.log_rpow hDe, Real.log_rpow hY0,
    Real.log_mul hD.ne' (Real.exp_pos h).ne', Real.log_exp] at hlog
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hDd : 0 < D * d := mul_pos hD hd
  have h1 : t * Real.log Y / 4 ≤ h + Real.log D := by
    by_contra hc
    have := mul_pos hDd (sub_pos.2 (not_le.mp hc))
    nlinarith
  have h2 : q / (6 * α) * (Real.log Y / 4) ≤ t * (Real.log Y / 4) :=
    mul_le_mul_of_nonneg_right ht (by linarith)
  have e : q * Real.log Y / (24 * α) = q / (6 * α) * (Real.log Y / 4) := by ring
  rw [e]
  linarith

/-- Theorem 4(2), eq. (1.12) forces `m > 2ⁿ`. -/
theorem thm4_2_wire_gap_proved (n : ℕ) {egap sA m dV b : ℝ} (he : 0 < egap) (hes : egap < sA)
    (hb : 0 < b) (hdV : 2 * b ≤ dV) (hm : 1 ≤ m)
    (hgap : sA * n * Real.log (dV / b) < egap * Real.log m) :
    (2 : ℝ) ^ n < m := by
  have h2 : (2 : ℝ) ≤ dV / b := by rw [le_div_iff₀ hb]; linarith
  have hlog2 : Real.log 2 ≤ Real.log (dV / b) := Real.log_le_log (by norm_num) h2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : 0 < m := by linarith
  have h1 : (n : ℝ) * Real.log 2 ≤ n * Real.log (dV / b) := mul_le_mul_of_nonneg_left hlog2 hn
  have h1' : 0 ≤ (n : ℝ) * Real.log (dV / b) := mul_nonneg hn (le_trans hlog2pos.le hlog2)
  have hstep : egap * (n * Real.log 2) ≤ sA * n * Real.log (dV / b) :=
    calc egap * (n * Real.log 2) ≤ egap * (n * Real.log (dV / b)) :=
          mul_le_mul_of_nonneg_left h1 he.le
      _ ≤ sA * (n * Real.log (dV / b)) := mul_le_mul_of_nonneg_right hes.le h1'
      _ = sA * n * Real.log (dV / b) := by ring
  have hlt : (n : ℝ) * Real.log 2 < Real.log m :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hstep hgap) he.le
  rw [← Real.log_pow] at hlt
  exact (Real.log_lt_log_iff (by positivity) hm0).1 hlt

set_option linter.unusedVariables false in
/-- Theorem 4(2), the placewise wall: `H_obs² > (m-1) n log D / 24`. -/
theorem thm4_2_placewise_proved (n : ℕ) {m h₂ T H D : ℝ} (hm : 1 ≤ m) (hD : 2 ≤ D) (hH : 0 ≤ H)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * H) (hh : ((n : ℝ) / 2) * Real.log D ≤ h₂)
    (hneg : (m - 1) * h₂ < 6 * T * H) :
    (m - 1) * n * Real.log D / 24 < H ^ 2 := by
  have hm1 : 0 ≤ m - 1 := by linarith
  have h1 : (m - 1) * ((n : ℝ) / 2 * Real.log D) ≤ (m - 1) * h₂ :=
    mul_le_mul_of_nonneg_left hh hm1
  have h2 : 6 * T * H ≤ 6 * (2 * H) * H := by nlinarith
  nlinarith

/-- Theorem 4(2): `H_obs ≥ 2^{n/3}` from the placewise wall, `m > 2ⁿ`, `D ≥ 2`, `n ≥ 24`. -/
theorem thm4_2_two_pow_proved {n m : ℕ} {H D : ℝ} (hn : 24 ≤ n) (hm : 2 ^ n < m) (hD : 2 ≤ D)
    (hH : 0 ≤ H) (hwall : ((m : ℝ) - 1) * n * Real.log D / 24 < H ^ 2) :
    (2 : ℝ) ^ ((n : ℝ) / 3) ≤ H := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ ((n : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hx]
  have hn24 : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hx3 : x ^ 3 = (2 : ℝ) ^ n := by
    have e : ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ (3 : ℕ) = (2 : ℝ) ^ (((n : ℝ) / 3) * ((3 : ℕ) : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hx, e, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at this
    rw [hx]; exact this
  have hm1 : (2 : ℝ) ^ n ≤ (m : ℝ) - 1 := by
    have h' : 2 ^ n + 1 ≤ m := hm
    have h'' : ((2 ^ n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h'
    push_cast at h''
    linarith
  have hlogD : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) hD
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2p : 0 < Real.log 2 := by linarith
  have hpow0 : (0 : ℝ) < 2 ^ n := by positivity
  have hA : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hBL : Real.log 2 ≤ (n : ℝ) / 24 * Real.log D := by
    have : 1 * Real.log D ≤ (n : ℝ) / 24 * Real.log D :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hstep : (2 : ℝ) ^ n * Real.log 2 ≤ ((m : ℝ) - 1) * n * Real.log D / 24 := by
    have e1 : ((m : ℝ) - 1) * n * Real.log D / 24 = ((m : ℝ) - 1) * ((n : ℝ) / 24 * Real.log D) := by
      ring
    rw [e1]
    calc (2 : ℝ) ^ n * Real.log 2 ≤ ((m : ℝ) - 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hm1 hl2p.le
      _ ≤ ((m : ℝ) - 1) * ((n : ℝ) / 24 * Real.log D) := mul_le_mul_of_nonneg_left hBL hA
  have hxl : 1 ≤ x * Real.log 2 := by nlinarith
  have hsq : x ^ 2 ≤ x ^ 3 * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hxl (sq_nonneg x)
    nlinarith
  rw [hx3] at hsq
  have hHx : x ^ 2 < H ^ 2 := by linarith
  nlinarith

set_option linter.unusedVariables false in
/-- Theorem 4(2), eq. (1.13): the Taylor wall `H_obs > (m-1) ρ log 2 / 18`. -/
theorem thm4_2_taylor_wall_proved {m h₂ T H ρ : ℝ} (hm : 1 ≤ m) (hT : 0 < T) (hρ : 0 < ρ)
    (hh : ρ * T * Real.log 2 / 3 ≤ h₂) (hneg : (m - 1) * h₂ < 6 * T * H) :
    (m - 1) * ρ * Real.log 2 / 18 < H := by
  have hm1 : 0 ≤ m - 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hh hm1
  have h2 : (m - 1) * ρ * Real.log 2 / 18 * (6 * T) < H * (6 * T) := by
    have e : (m - 1) * ρ * Real.log 2 / 18 * (6 * T) = (m - 1) * (ρ * T * Real.log 2 / 3) := by
      ring
    rw [e]
    linarith
  exact lt_of_mul_lt_mul_right h2 (by linarith)

/-- Theorem 5, last step: a probe-only separator exists iff `S₁` is injective and its image
meets the sum of the helper images trivially. -/
theorem thm5_probe_separator_iff_proved {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (S₁ : U →ₗ[K] V) (D : ∀ i, W i →ₗ[K] V) :
    (∃ L : V →ₗ[K] U, L ∘ₗ S₁ = LinearMap.id ∧ ∀ i, L ∘ₗ D i = 0) ↔
      Function.Injective S₁ ∧ Disjoint (LinearMap.range S₁) (⨆ i, LinearMap.range (D i)) := by
  constructor
  · rintro ⟨L, hL, hD⟩
    have hli : Function.LeftInverse L S₁ := fun u => by
      simpa using LinearMap.congr_fun hL u
    have hP : (⨆ i, LinearMap.range (D i)) ≤ LinearMap.ker L := by
      refine iSup_le fun i => ?_
      intro v hv
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (hD i) w
    refine ⟨hli.injective, ?_⟩
    rw [Submodule.disjoint_def]
    intro v hv1 hv
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hv1
    have h0 : L (S₁ u) = 0 := hP hv
    rw [hli u] at h0
    rw [h0, map_zero]
  · rintro ⟨hinj, hdisj⟩
    have hker : LinearMap.ker ((⨆ i, LinearMap.range (D i)).mkQ ∘ₗ S₁) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
      have h0 : S₁ u = 0 :=
        Submodule.disjoint_def.1 hdisj _ (LinearMap.mem_range_self S₁ u) hu
      exact hinj (h0.trans (map_zero S₁).symm)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    refine ⟨g ∘ₗ (⨆ i, LinearMap.range (D i)).mkQ, ?_, fun i => ?_⟩
    · rw [LinearMap.comp_assoc]
      exact hg
    · refine LinearMap.ext fun w => ?_
      have hw : D i w ∈ ⨆ i, LinearMap.range (D i) :=
        (le_iSup (fun i => LinearMap.range (D i)) i) (LinearMap.mem_range_self (D i) w)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).2 hw, map_zero]

end SixExp
