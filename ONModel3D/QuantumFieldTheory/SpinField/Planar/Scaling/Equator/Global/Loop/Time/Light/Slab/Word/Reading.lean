module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Slab

/-! # Two successive finite-volume limits for digit-matrix insertions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


variable {ν : ProbabilityMeasure Config} {F G : Config → ℂ}

/-- Two regularity facts for the two successive limits. The second holds
for every periodic spin field, even when a site is exactly on a digit cut. -/
structure Regular (ν : ProbabilityMeasure Config) (F : Config → ℂ) : Prop where
  continuous : ∀ᵐ σ ∂ν.toMeasure, ContinuousAt F σ
  sample : ∀ {T : Type} [AddCommGroup T] (p : Site →+ T) (η : PeriodicConfig 2 T),
    Tendsto (fun n => F (Torus.sample Angular.canonical p n η)) atTop (𝓝 (F (extendPeriod p η)))

theorem Regular.mul (hF : Regular ν F) (hG : Regular ν G) :
    Regular ν (fun σ => F σ * G σ) where
  continuous := by
    filter_upwards [hF.continuous,hG.continuous] with σ h₁ h₂
    exact h₁.mul h₂
  sample p η := (hF.sample p η).mul (hG.sample p η)

theorem regular_kernel (hν : IsFreeBoundaryState betaChi ν) {s : Finset Bit}
    (M : Matrix (Row s) (Row s) ℂ) (t : ℤ) :
    Regular ν (translate t (Assembly.kernel M)) where
  continuous := by
    apply Torus.ae_continuousAt_translate hν
    have he : ∀ᵐ σ ∂ν.toMeasure, ∀ i : Assembly.Entry s,
        ContinuousAt (Block.value (gate i.1 i.2)) σ :=
      eventually_all.mpr fun i => Torus.gate_continuousAt hν _
    filter_upwards [he] with σ hσ
    unfold ContinuousAt Assembly.kernel Assembly.expansion
    apply tendsto_finsetSum
    exact fun i _ => (hσ i).tendsto.const_mul (M i.1 i.2)
  sample p η := by
    unfold Recovery.Plane.Sheet.Mirror.Time.translate Function.comp Assembly.kernel Assembly.expansion
    apply tendsto_finsetSum
    exact fun i _ => (Torus.sample_gate_tendsto Angular.canonical p
      (fun _ => Angular.read_canonical) Angular.canonical_tendsto (gate i.1 i.2) t η).const_mul
        (M i.1 i.2)

theorem regular_first (hν : IsFreeBoundaryState betaChi ν) {s : Finset Bit}
    (M : Matrix (Row s) (Row s) ℂ) : Regular ν (Assembly.kernel M) := by
  simpa only [Recovery.Plane.Sheet.Mirror.Time.translate_zero] using regular_kernel hν M 0

def average {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (p : Site →+ T) (n : ℕ) (F : Config → ℂ) : ℂ :=
  Torus.averageWith Angular.canonical betaChi p n
    (fun u => F (extendPeriod p (Angular.canonical n ∘ u)))

theorem Regular.average_at (h : Regular ν F) (hB : Bounded F)
    {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T) :
    Tendsto (fun n => average p n F) atTop
      (𝓝 (∫ η, F (extendPeriod p η) ∂(torusLaw 2 betaChi p).toMeasure)) := by
  obtain ⟨C,hC⟩ := hB
  exact Torus.averageWith_tendsto Angular.canonical betaChi p Angular.canonical_tendsto
    _ (fun _ _ => hC _) (.of_forall (h.sample p))

local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face
  (ProbabilityMeasure.toMeasure v)

theorem average_span {hν : IsFreeBoundaryState betaChi ν} {A : Plane.Whole ν →L[ℂ] Plane.Whole ν}
    {n : ℕ} (a : Recovery.Plane.Sheet.Mirror.Time.Span hν n A) (h : Regular ν a.value)
    {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (p : ∀ i, Site →+ G i)
    (hp : ∀ S : Finset Site, ∀ᶠ i in atTop, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun v : ℕ × ℕ => average (p v.1) v.2 a.value)
      (atTop.curry atTop) (𝓝 ⟪Ω(ν),A (Ω(ν))⟫) := by
  rw [← a.integral]
  obtain ⟨C,hC⟩ := a.bounded
  have hg := Torus.finite_integral hν p hp (a.future.mono (observed_le 2 _) le_rfl)
    h.continuous hC
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi
  filter_upwards [Metric.tendsto_nhds.mp (h.average_at a.bounded (p i)) _ (half_pos hε)] with n hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hn hi).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
