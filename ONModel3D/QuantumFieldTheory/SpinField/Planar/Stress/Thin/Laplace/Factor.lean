module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded

/-! # Finite products of pinned and weakly inserted densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

theorem Bounds.bounded (h : Bounds ν H Hπ C) (i : Site) : Bounded (H i) :=
  ⟨h.measurable _, C, fun ω => (abs_of_nonneg (h.bound i ω).1).le.trans (h.bound i ω).2⟩

theorem Bounds.bounded_pi (h : Bounds ν H Hπ C) (i : Site) : Bounded (Hπ i) :=
  ⟨h.measurable_pi _, C, fun ω =>
    (abs_of_nonneg (h.bound_pi i ω).1).le.trans (h.bound_pi i ω).2⟩

theorem Bounds.bounded_read (h : Bounds ν H Hπ C) (V : Finset Site) (p : Site → ℝ) :
    Bounded (read H V p) :=
  Bounded.sum V (fun i => ((h.bounded i).sub (Bounded.const 1)).const_mul (p i))

theorem Bounds.bounded_read_pi (h : Bounds ν H Hπ C) (V : Finset Site) (p : Site → ℝ) :
    Bounded (read Hπ V p) :=
  Bounded.sum V (fun i => ((h.bounded_pi i).sub (Bounded.const 1)).const_mul (p i))

theorem bounded_exp {f : Ω → ℝ} (h : Bounded f) : Bounded fun ω => Real.exp (f ω) := by
  obtain ⟨A, hA⟩ := h.bound
  exact ⟨h.meas.exp, Real.exp A, fun ω => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hA _))⟩

/-- A fixed set of pins followed by weak insertions. -/
def factor (H : Site → Ω → ℝ) (J V : Finset Site) (p : Site → ℝ) (ω : Ω) : ℝ :=
  (∏ j ∈ J, H j ω) * ∏ i ∈ V, (1 + p i * H i ω)

theorem Bounds.factor_bounded (h : Bounds ν H Hπ C) (J V : Finset Site) (p : Site → ℝ) :
    Bounded (factor H J V p) :=
  (Bounded.prod J h.bounded).mul
    (Bounded.prod V fun i => (Bounded.const 1).add ((h.bounded i).const_mul (p i)))

theorem Bounds.factor_nonneg (h : Bounds ν H Hπ C) (J : Finset Site)
    (hp : ∀ i ∈ V, 0 ≤ p i) (ω : Ω) : 0 ≤ factor H J V p ω :=
  mul_nonneg (Finset.prod_nonneg fun j _ => (h.bound j ω).1)
    (Finset.prod_nonneg fun i hi =>
      add_nonneg zero_le_one (mul_nonneg (hp i hi) (h.bound i ω).1))

omit [MeasurableSpace Ω] in
theorem factor_hard {i : Site} (hi : i ∉ J) (ω : Ω) :
    factor H (insert i J) V p ω = H i ω * factor H J V p ω := by
  rw [factor, factor, Finset.prod_insert hi, mul_assoc]

variable [IsFiniteMeasure ν]

theorem Bounds.insert_factor (h : Bounds ν H Hπ C) {i : Site} (hi : i ∉ V)
    (hj : i ∉ J) (p : Site → ℝ) {f : Ω → ℝ} (hf : Bounded f) :
    (∫ ω, f ω * factor H J (insert i V) p ω ∂ν) =
      (∫ ω, f ω * factor H J V p ω ∂ν) +
        p i * ∫ ω, f ω * factor H (insert i J) V p ω ∂ν := by
  have he (ω : Ω) : f ω * factor H J (insert i V) p ω =
      f ω * factor H J V p ω + p i * (f ω * factor H (insert i J) V p ω) := by
    rw [factor_hard hj]
    simp only [factor, Finset.prod_insert hi]
    ring
  simp only [he]
  rw [integral_add ((hf.mul (h.factor_bounded J V p)).integrable ν)
    (((hf.mul (h.factor_bounded (insert i J) V p)).const_mul (p i)).integrable ν),
    integral_const_mul]

theorem Bounds.insert_mean (h : Bounds ν H Hπ C) {i : Site} (hi : i ∉ V)
    (hj : i ∉ J) (p : Site → ℝ) :
    (∫ ω, factor H J (insert i V) p ω ∂ν) =
      (∫ ω, factor H J V p ω ∂ν) +
        p i * ∫ ω, factor H (insert i J) V p ω ∂ν := by
  simpa only [one_mul] using h.insert_factor hi hj p (Bounded.const 1)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
