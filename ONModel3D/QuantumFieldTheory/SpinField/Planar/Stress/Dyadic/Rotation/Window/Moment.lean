module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Reading

/-! # The growing-order estimate for overlapping, repeated real windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real Scaling QFTInfra.Field.CorrelationFunction

variable {ν : Law} {R N : ℝ} {n m : ℕ}

/-- Constants needed to integrate the estimates. The order cutoff only
enters through `PlaneBound` and the comparison with `2*N`. -/
structure Control (ν : Law) (R N : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  pos : 0 < R
  pair : ∃ p C : ℝ, 0 < p ∧ p < 3/4 ∧ 0 < C ∧ Large p C N ∧ PairBound ν R p C

theorem control {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ B : ℝ, ∀ R ≥ B, ∀ N ≥ B, Control ν R N := by
  obtain ⟨p, hp, hu⟩ := exists_between h.upper
  obtain ⟨C, hC, he⟩ := pairBound hν hS h hp
  obtain ⟨a, ha⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (large_eventually p C)
  refine ⟨max a b, fun R hR N hN => ?_⟩
  obtain ⟨hc, hr⟩ := ha R ((le_max_left _ _).trans hR)
  exact ⟨hν, zero_lt_one.trans_le hr, p, C, by linarith [h.lower], hu, hC,
    hb N ((le_max_right _ _).trans hN), hc⟩

theorem Control.large (h : Control ν R N) : 100 ≤ N := by
  obtain ⟨_, _, _, _, _, hl, _⟩ := h.pair
  exact hl.base

/-- Comparison of the actual moments, before adding any Gaussian noise. -/
theorem Control.read_le (h : Control ν R N) (hq : PlaneBound ν R N m)
    (hn : (n:ℝ) ≤ 2*N) (hm : n < m) {f : Fin n → Weight}
    (hf : ∀ i, WindowBound N (f i)) (l : Fin n → Fin 2) (g : SpinGroup 3) :
    |(∫ σ, ∏ i, read ν R (rotate g (f i)) (l i) σ ∂ν.toMeasure) -
      (∫ σ, ∏ i, read ν R (f i) (l i) σ ∂ν.toMeasure)| ≤ exp (-(N^5)) := by
  have he := read_product ν R hf l 1
  simp only [rotate_one] at he
  rw [read_product ν R hf l g, he]
  obtain ⟨_, _, hp, hu, hC, hl, hb⟩ := h.pair
  exact hq.smeared_le hb h.free h.pos.le hC hp hu hl hn hm l (product f)
    (product_measurable hf) (fun x => (product_le hf x).trans (hl.weight_le hn)) g

/-- Arbitrary repeated sensor indices, without a restriction on their total
number apart from the magnetic order of the moment under consideration. -/
theorem Control.moments (h : Control ν R N) (hq : PlaneBound ν R N m)
    (hm : (m:ℝ) ≤ 2*N) {I : Type*} {f : I → Weight}
    (hf : ∀ i, WindowBound N (f i)) (l : I → Fin 2) (g : SpinGroup 3) :
    Chain.Report.Moments ν (fun i => read ν R (rotate g (f i)) (l i))
      (fun i => read ν R (f i) (l i)) m (exp (-(N^5))) :=
  fun _ hn v => h.read_le hq ((Nat.cast_le.mpr hn.le).trans hm) hn
    (f := f ∘ v) (fun j => hf (v j)) (l ∘ v) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
