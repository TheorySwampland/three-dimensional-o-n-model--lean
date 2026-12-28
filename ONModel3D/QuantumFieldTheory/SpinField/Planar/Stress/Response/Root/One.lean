module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Row

/-! Testing one ordinary root in the full augmented posterior and
replacing it by the physical recentered crop. The only approximation
in this step is the posterior change in the short tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Chain.Detector (joint)
open Mesh.Root (Trim)


variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {k n : ℕ} {h M a B : ℝ}

private theorem compare_integrals {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G P : Ω → ℝ} {Z D : ℝ}
    (hi : Integrable (fun p => G p * P p) μ)
    (he : (∫ p, G p * P p ∂μ) = Z)
    (hd : Chain.MeanAbs μ (fun p => (F p - G p) * P p) D) :
    Integrable (fun p => F p * P p) μ ∧ |(∫ p, F p * P p ∂μ) - Z| ≤ D := by
  have hf : Integrable (fun p => F p * P p) μ :=
    (hd.integrable.add hi).congr (.of_forall fun p => by
      simp only [Pi.add_apply, sub_mul, sub_add_cancel])
  refine ⟨hf, ?_⟩
  rw [← he, ← integral_sub hf hi]
  simp_rw [← sub_mul]
  exact hd.estimate

def tested (ν : Grid.Law) (T : Grid.Table (I ⊕ Fin 2)) (u : Test) (w c : ℝ)
    (p : Probe.Sample (I ⊕ Fin 2)) : ℝ :=
  report ν T u w p * (Probe.product T p - c)

theorem compare_one (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (ha : 0 < a) (hB : 1 ≤ B)
    (l : Site) (t : Grid.Net.Public H) (u : Test)
    (e : Grid.Net.Index k M ↪ I ⊕ Fin 2) (he : ∀ i j, e i ≠ .inr j)
    (hT : Probe.FiniteMoment ν T) (z : Spacing → Spacing) (c : ℝ) (x y : Point 2) (j : I)
    (hb : Probe.Bounds ν h a B (Probe.extend T z (mesh n) h c x y))
    (hr : Trim {Probe.extend T z (mesh n) h c x y with root := .inl j}
      (localTable ν W H k n h M l t) e (h*M)) :
    let U := {Probe.extend T z (mesh n) h c x y with root := Sum.inl j}
    let V := localTable ν W H k n h M l t
    let m := Probe.meanProduct ν z (mesh n) h c x y
    let F := tested ν U u (h*M) m
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      |(∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) -
        c ^ 2 * localPair ν W H k n h M u l (Probe.signalProduct z (mesh n) h x y) t| ≤
      Probe.rootPrice ν h a B U V e u m (h*M) := by
  intro U V m F
  obtain ⟨hi, hz⟩ := local_integral hν W H hk hh hℓ M l t u e he hT z c x y
  have hd := Probe.short_report (hb.reroot (.inl j)) hr hh ha hB u m
  exact compare_integrals (F := report ν U u (h*M))
    (G := fun p => report ν V u (h*M) (Trim.restrict e p))
    (P := fun p => Probe.product U p - m) hi hz hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
