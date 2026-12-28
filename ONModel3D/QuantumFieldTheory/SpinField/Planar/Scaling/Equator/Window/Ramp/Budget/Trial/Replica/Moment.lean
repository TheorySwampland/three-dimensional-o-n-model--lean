module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Moment.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Moment.Weight

/-! # Arbitrary moments of the joint reference experiment

The magnetic answers and white noises are independent under the
reference law. After introducing the spin copies their contributions
to every moment factor at fixed spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset Magnetic Magnetic.Joint

theorem joint_moment (μ : Channel.State) (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    {f : Channel.Field → ℝ} (hf : Continuous f) (k : ℕ) :
    Integrable (fun p => (∫ σ, f σ * Signs.product A p.2 σ * gaussian X D p.1 σ
      ∂μ.toMeasure)^k) referenceLaw ∧
      (∫ p, (∫ σ, f σ * Signs.product A p.2 σ * gaussian X D p.1 σ ∂μ.toMeasure)^k
        ∂referenceLaw) =
        ∫ ω : Fin k → Channel.Field, (∏ i, f (ω i)) *
          (∫ y, ∏ i, Signs.product A y (ω i) ∂bits) *
          (∫ z, ∏ i, gaussian X D z (ω i) ∂White.noise) ∂Measure.pi fun _ => μ.toMeasure := by
  have hm : Measurable (fun p : (Fin k → Channel.Field) × Output =>
      ∏ i, f (p.1 i) * Signs.product A p.2.2 (p.1 i)) :=
    (sign_measurable A hf k).comp (measurable_fst.prodMk measurable_snd.snd)
  obtain ⟨C,hC⟩ := sign_bound A hf k
  have hi := (replica_weight μ X D k).bdd_mul hm.aestronglyMeasurable
    (c := C) (ae_of_all _ fun p => hC p.1 p.2.2)
  let g := fun p : Output => fun σ => f σ * Signs.product A p.2 σ * gaussian X D p.1 σ
  have ht : Integrable (fun p : (Fin k → Channel.Field) × Output => ∏ i, g p.2 (p.1 i))
      ((Measure.pi fun _ => μ.toMeasure).prod referenceLaw) := by
    simp only [g, prod_mul_distrib] at hi ⊢
    exact hi
  obtain ⟨h₁,h₂⟩ := power_exchange μ g k ht
  refine ⟨h₁,h₂.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))⟩
  dsimp only [g]
  let F := fun y => ∏ i, Signs.product A y (ω i)
  let G := fun z => ∏ i, gaussian X D z (ω i)
  simp only [prod_mul_distrib, mul_assoc, integral_const_mul]
  refine congrArg ((∏ i, f (ω i)) * ·) ?_
  change (∫ p, F p.2 * G p.1 ∂White.noise.prod bits) =
    (∫ y, F y ∂bits) * (∫ z, G z ∂White.noise)
  rw [mul_comm, ← integral_prod_mul G F]
  exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
