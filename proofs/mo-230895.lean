import OMAStatements.S_mo_230895

-- Problem: Spectra of certain totally positive matrices
-- Upstream: formal-conjectures statements/mo-230895.lean:0 (declaration OMA.S_mo_230895.main)
-- Credit: @MattPrig
-- Disproof of OMA.S_mo_230895.main using the explicit spectrum (7/5, 6/5, 25/42).

open Polynomial

private lemma entry_pos {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : OMA.S_mo_230895.IsStrictlyTotallyPositive A) (i j : Fin 3) : 0 < A i j := by
  have hmono : ∀ x : Fin 3, StrictMono (fun _ : Fin 1 => x) := fun _ a b hab => by
    fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  simpa [Matrix.det_fin_one] using h 1 (fun _ => i) (fun _ => j) (hmono i) (hmono j)

private lemma diag_gt_one {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : OMA.S_mo_230895.InSetS A) (i : Fin 3) : 1 < A i i := by
  have hmono : StrictMono (fun _ : Fin 1 => i) := fun a b hab => by
    fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)
  simpa [Matrix.det_fin_one] using h.2.1 1 (fun _ => i) (by norm_num) (by norm_num) hmono

private lemma minor2_gt_one {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : OMA.S_mo_230895.InSetS A) {i j : Fin 3} (hij : i < j) :
    1 < A i i * A j j - A i j * A j i := by
  let r : Fin 2 → Fin 3 := fun t => if t = 0 then i else j
  have hr : StrictMono r := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [r]
  simpa [Matrix.det_fin_two, r] using h.2.1 2 r (by norm_num) (by norm_num) hr

private lemma charpoly_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly =
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
        C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) +
           (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
           (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X -
        C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.isValue, Fin.reduceEq, not_false_eq_true, map_add, map_sub, map_mul]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230895.main) := by
  intro hmain
  obtain ⟨A, hS, hchar⟩ := hmain (7 / 5) (6 / 5) (25 / 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let M12 : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  let M13 : ℝ := A 0 0 * A 2 2 - A 0 2 * A 2 0
  let M23 : ℝ := A 1 1 * A 2 2 - A 1 2 * A 2 1
  have hRHS : (X - C (7 / 5 : ℝ)) * (X - C (6 / 5 : ℝ)) * (X - C (25 / 42 : ℝ)) =
      X ^ 3 - C (671 / 210 : ℝ) * X ^ 2 + C (3389 / 1050 : ℝ) * X - C (1 : ℝ) := by
    have h1 : (671 / 210 : ℝ) = 7 / 5 + 6 / 5 + 25 / 42 := by norm_num
    have h2 : (3389 / 1050 : ℝ) = (7 / 5) * (6 / 5) + (6 / 5) * (25 / 42) + (25 / 42) * (7 / 5) := by
      norm_num
    have h3 : (1 : ℝ) = (7 / 5) * (6 / 5) * (25 / 42) := by norm_num
    rw [h1, h2, h3]
    simp only [map_add, map_mul]
    ring
  have hpoly :
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 + C (M12 + M13 + M23) * X - C A.det =
      X ^ 3 - C (671 / 210 : ℝ) * X ^ 2 + C (3389 / 1050 : ℝ) * X - C (1 : ℝ) := by
    rw [← charpoly_fin3 A, hchar, hRHS]
  have htr : A 0 0 + A 1 1 + A 2 2 = 671 / 210 := by
    have hc := congr_arg (fun P : Polynomial ℝ => P.coeff 2) hpoly
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at hc
    norm_num at hc
    linarith
  have he2 : M12 + M13 + M23 = 3389 / 1050 := by
    have hc := congr_arg (fun P : Polynomial ℝ => P.coeff 1) hpoly
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X] at hc
    norm_num at hc
    linarith
  have hdet : A.det = 1 := hS.2.2
  have ha01 : 0 < A 0 1 := entry_pos hS.1 0 1
  have ha02 : 0 < A 0 2 := entry_pos hS.1 0 2
  have ha10 : 0 < A 1 0 := entry_pos hS.1 1 0
  have ha12 : 0 < A 1 2 := entry_pos hS.1 1 2
  have ha20 : 0 < A 2 0 := entry_pos hS.1 2 0
  have ha21 : 0 < A 2 1 := entry_pos hS.1 2 1
  let δ₁ : ℝ := A 0 0 - 1
  let δ₂ : ℝ := A 1 1 - 1
  let δ₃ : ℝ := A 2 2 - 1
  let η₁ : ℝ := M23 - 1
  let η₂ : ℝ := M13 - 1
  let η₃ : ℝ := M12 - 1
  have hδ1 : 0 < δ₁ := sub_pos.mpr (diag_gt_one hS 0)
  have hδ2 : 0 < δ₂ := sub_pos.mpr (diag_gt_one hS 1)
  have hδ3 : 0 < δ₃ := sub_pos.mpr (diag_gt_one hS 2)
  have hη1 : 0 < η₁ := sub_pos.mpr (minor2_gt_one hS (by decide : (1 : Fin 3) < 2))
  have hη2 : 0 < η₂ := sub_pos.mpr (minor2_gt_one hS (by decide : (0 : Fin 3) < 2))
  have hη3 : 0 < η₃ := sub_pos.mpr (minor2_gt_one hS (by decide : (0 : Fin 3) < 1))
  have hδ_sum : δ₁ + δ₂ + δ₃ = 41 / 210 := by
    dsimp [δ₁, δ₂, δ₃]; linarith
  have hη_sum : η₁ + η₂ + η₃ = 239 / 1050 := by
    dsimp [η₁, η₂, η₃]; linarith
  have hdet_id :
      A.det - 1 = (η₁ + η₂ + η₃) - (δ₁ + δ₂ + δ₃) +
        (δ₁ * η₁ + δ₂ * η₂ + δ₃ * η₃) -
        2 * (δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁) -
        2 * (δ₁ * δ₂ * δ₃) +
        (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1) := by
    rw [Matrix.det_fin_three]
    dsimp [δ₁, δ₂, δ₃, η₁, η₂, η₃, M12, M13, M23]
    ring
  have hpair : 3 * (δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁) ≤ (δ₁ + δ₂ + δ₃) ^ 2 := by
    nlinarith [sq_nonneg (δ₁ - δ₂), sq_nonneg (δ₂ - δ₃), sq_nonneg (δ₃ - δ₁)]
  have htriple : δ₁ * δ₂ * δ₃ ≤ (δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁) * (δ₁ + δ₂ + δ₃) := by
    have h1 : δ₁ * δ₂ * δ₃ ≤ δ₁ * δ₂ * (δ₁ + δ₂ + δ₃) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hδ1 hδ2).le
    have h2 : δ₁ * δ₂ * (δ₁ + δ₂ + δ₃) ≤ (δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁) * (δ₁ + δ₂ + δ₃) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hδ2 hδ3, mul_pos hδ3 hδ1]) (by linarith)
    exact h1.trans h2
  have hpos1 : 0 < δ₁ * η₁ + δ₂ * η₂ + δ₃ * η₃ := by positivity
  have hpos2 : 0 < A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 := by positivity
  have hbound : 2 * (δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁) + 2 * (δ₁ * δ₂ * δ₃) < 17 / 525 := by
    have hp2 : δ₁ * δ₂ + δ₂ * δ₃ + δ₃ * δ₁ ≤ (41 / 210 : ℝ) ^ 2 / 3 := by
      rw [hδ_sum] at hpair; linarith
    have hp3 : δ₁ * δ₂ * δ₃ ≤ ((41 / 210 : ℝ) ^ 2 / 3) * (41 / 210 : ℝ) := by
      rw [hδ_sum] at htriple
      exact htriple.trans (mul_le_mul_of_nonneg_right hp2 (by norm_num))
    linarith [show (2 : ℝ) * ((41 / 210 : ℝ) ^ 2 / 3) +
      2 * (((41 / 210 : ℝ) ^ 2 / 3) * (41 / 210 : ℝ)) < 17 / 525 by norm_num]
  linarith
