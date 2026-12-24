module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Shell

/-! Closing the mixed convolution by induction. A quadratic loss in the
dyadic index suffices for the outer estimate, so no lower growth bound
on the charge mass is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Bridge.Arm (IsVisit)

variable {β : ℝ} [IsBoundaryPhase β]

private theorem reading_bound {A T Y C D m : ℝ}
    (hC : 0 < C) (hD : 1 ≤ D) (hm : 1 ≤ m) (hy : 0 ≤ Y)
    (h : A ≤ C * (Y + T)) (ht : T ≤ D * m^2 * Y) :
    A ≤ 2 * C * D * m^2 * Y := by
  have h₁ : Y ≤ D * m^2 * Y := le_mul_of_one_le_left hy
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hm))
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ ht) hC.le).trans_eq (by ring))

/-- If the axial cost is bounded by the mass plus the accumulated
convolution, each new shell can add at most a linear multiple of the
mass. The initial values enter only in the constant. -/
theorem close_square {A T Y : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hA : ∀ n, 0 ≤ A n) (hY : ∀ n, 1 ≤ Y n) (hm : Monotone Y)
    (h : ∀ n, A n ≤ C * (Y n + T n))
    (hs : ∀ n, T (n+1) ≤ T n + 12500 * Real.sqrt (A n * Y n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, A n ≤ B * ((n:ℝ)+1)^2 * Y n := by
  let D := max (max 1 (T 0)) (2 * C * 12500^2)
  have hd : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hd' : 0 < D := zero_lt_one.trans_le hd
  have hD : 2 * C * 12500^2 ≤ D := le_max_right _ _
  have ht (n : ℕ) : T n ≤ D * ((n:ℝ)+1)^2 * Y n := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_pow,mul_one]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hd'.le (hY 0))
    | succ n ih =>
      let m := (n:ℝ)+1
      have hm₁ : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
      have hy := zero_lt_one.trans_le (hY n)
      have hread := reading_bound hC hd hm₁ hy.le (h n) ih
      have hstep : 12500 * Real.sqrt (A n * Y n) ≤ D * m * Y n := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt (mul_nonneg (hA n) hy.le)]
        calc
          _ ≤ 12500^2 * (2 * C * D * m^2 * Y n * Y n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hread hy.le) (by norm_num)
          _ = (2 * C * 12500^2) * (D * (m * Y n)^2) := by ring
          _ ≤ D * (D * (m * Y n)^2) := mul_le_mul_of_nonneg_right hD (by positivity)
          _ = _ := by ring
      rw [Nat.cast_succ]
      refine (hs n).trans ((add_le_add ih hstep).trans ?_)
      calc
        _ = D * (m^2 + m) * Y n := by unfold m; ring
        _ ≤ D * (m+1)^2 * Y (n+1) := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith only [hm₀] : m^2 + m ≤ (m+1)^2) hd'.le)
          (hm (Nat.le_succ n)) hy.le (by positivity)
  exact ⟨2 * C * D, by positivity, fun n =>
    reading_bound hC hd (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (zero_le_one.trans (hY n)) (h n) (ht n)⟩

local notation "μ" => XY.freeState β

variable {P : Site → ℝ}

theorem square_of_position (hp : IsVisit β P)
    (hl : ∀ {u : ℕ} {z : Site}, (∑ i, (z i).natAbs) ≤ u → P (Pi.single 0 (u:ℤ)) ≤ P z)
    (hu : ∀ {v : ℕ} {x : Site}, (v:ℝ) ≤ ‖x‖ → P x ≤ P (Pi.single 0 (v:ℤ))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      axialSquare P n ≤ B * ((n:ℝ)+1)^2 * Charge.mass μ (2^n) := by
  have hν := Threshold.free_boundary (β := β)
  let C := max 65536 (∑ j ∈ Finset.range 4, axialSquare P j)
  have hc : 65536 ≤ C := le_max_left _ _
  refine close_square (T := mixedSum β P) (by exact lt_of_lt_of_le (by norm_num) hc)
    (axialSquare_nonneg P) (fun n => Charge.one_le_mass hν _)
    (fun _ _ h => Charge.mass_mono hν (Nat.pow_le_pow_right (by decide) h)) ?_
    (mixedSum_step hp hu)
  intro n
  have hm : 1 ≤ Charge.mass μ (2^n) + mixedSum β P n :=
    (Charge.one_le_mass hν _).trans (le_add_of_nonneg_right (mixedSum_nonneg hp _))
  by_cases hn : 4 ≤ n
  · exact (axial_square_le axis_lower hp hl hn).trans
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hm))
  · have he := Finset.single_le_sum (f := axialSquare P) (fun j _ => axialSquare_nonneg P j)
      (Finset.mem_range.mpr (not_le.mp hn))
    exact (he.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (by linarith only [hc] : 0 ≤ C) hm)

theorem visitBound_of_position {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState β ν) (hp : IsVisit β P)
    (hl : ∀ {u : ℕ} {z : Site}, (∑ i, (z i).natAbs) ≤ u → P (Pi.single 0 (u:ℤ)) ≤ P z)
    (hu : ∀ {v : ℕ} {x : Site}, (v:ℝ) ≤ ‖x‖ → P x ≤ P (Pi.single 0 (v:ℤ)))
    (hY : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      Real.logb 2 (Charge.mass ν (2^n)) ≤ ε * n + C) :
    ArmLoss.VisitBound (ArmLoss.pointLog P) := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_boundary] at hY
  obtain ⟨B,hB,hs⟩ := square_of_position hp hl hu
  exact visitBound_of_square Threshold.free_boundary hp.pos hB hs hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
