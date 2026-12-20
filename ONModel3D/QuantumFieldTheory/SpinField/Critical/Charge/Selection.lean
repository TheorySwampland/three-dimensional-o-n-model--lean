module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTaylor

/-! Common angular rotations select one Taylor coefficient. This
identifies both the value and the first derivative of the charged
partition function at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter MeasureTheory QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℂ} {turn : Circle → Ω → Ω}

omit [CompactSpace Ω] [IsFiniteMeasure μ] in
theorem moment_unbalanced {p q : ℕ} (hpq : p ≠ q)
    (hm : ∀ a, MeasurePreserving (turn a) μ μ) (hX : Continuous X) (hY : Continuous Y)
    (hx : ∀ a ω, X (turn a ω) = (a : ℂ)^p * X ω)
    (hy : ∀ a ω, Y (turn a ω) = conj (a : ℂ) * Y ω) :
    (∫ ω, X ω * Y ω ^ q ∂μ) = 0 := by
  obtain ⟨a,ha⟩ : ∃ a : Circle, (a : ℂ)^p * conj ((a : ℂ)^q) ≠ 1 := by
    by_contra! h
    have he := angular_orthogonality p q
    simp_rw [h] at he
    simp [hpq] at he
  have he (ω : Ω) : X (turn a ω) * Y (turn a ω)^q =
      ((a : ℂ)^p * conj ((a : ℂ)^q)) * (X ω * Y ω^q) := by
    rw [hx,hy,mul_pow,map_pow]
    ring
  have hi := integral_map (μ := μ) (f := fun ω => X ω * Y ω ^ q) (hm a).measurable.aemeasurable
    ((hX.mul (hY.pow q)).aestronglyMeasurable)
  rw [(hm a).map_eq] at hi
  simp_rw [he] at hi
  rw [integral_const_mul] at hi
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ha)
  rw [sub_mul,one_mul,← hi,sub_self]

theorem integral_selected (p : ℕ) (hm : ∀ a, MeasurePreserving (turn a) μ μ)
    (hX : Continuous X) (hY : Continuous Y)
    (hx : ∀ a ω, X (turn a ω) = (a : ℂ)^p * X ω)
    (hy : ∀ a ω, Y (turn a ω) = conj (a : ℂ) * Y ω) :
    (∫ ω, X ω * Complex.exp (Y ω) ∂μ) =
      (∫ ω, X ω * Y ω ^ p ∂μ) / (p.factorial : ℂ) := by
  let term (n : ℕ) (ω : Ω) := X ω * (Y ω ^ n / (n.factorial : ℂ))
  let b (n : ℕ) (ω : Ω) := ‖X ω‖ * (‖Y ω‖^n / (n.factorial : ℝ))
  have hb (ω : Ω) : HasSum (fun n => b n ω) (‖X ω‖ * Real.exp ‖Y ω‖) :=
    (exp_series _).mul_left _
  have h : HasSum (fun n => ∫ ω, term n ω ∂μ) (∫ ω, X ω * Complex.exp (Y ω) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence b
      (fun n => (hX.mul ((hY.pow n).div_const _)).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => (hb ω).summable) ?_
      (Eventually.of_forall fun ω => (AngularCharge.cexp_series _).mul_left _)
    · simp only [term,b,norm_mul,norm_div,norm_pow,Complex.norm_natCast,le_rfl]
    · simp_rw [fun ω => (hb ω).tsum_eq]
      exact (hX.norm.mul hY.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [term,← mul_div_assoc,integral_div] at h
  exact h.unique (hasSum_single p (fun n hn => by
    rw [moment_unbalanced hn.symm hm hX hY hx hy,zero_div]))

variable {V : Type} [Fintype V]

def spinTurn (a : Circle) (z : Rotor) : Rotor := (z.1,a * z.2)

def turnAll (a : Circle) (ω : V → Rotor) : V → Rotor := fun v => spinTurn a (ω v)

theorem spinTurn_preserving (w : Profile) (a : Circle) :
    MeasurePreserving (spinTurn a) (rotorLaw w) (rotorLaw w) :=
  (MeasurePreserving.id (lineLaw w)).prod (measurePreserving_mul_left XY.uniform a)

theorem turnAll_preserving (w : V → Profile) (a : Circle) :
    MeasurePreserving (turnAll a) (productLaw w) (productLaw w) :=
  measurePreserving_pi _ _ (f := fun _ => spinTurn a) (fun i => spinTurn_preserving (w i) a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
