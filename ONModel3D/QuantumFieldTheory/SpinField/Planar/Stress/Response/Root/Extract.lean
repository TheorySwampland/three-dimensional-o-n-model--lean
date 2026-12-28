module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Quadratic

/-! The retained physical subtable evaluates to the centered local
reading of the conditional rooted plan, before averaging the public
marks or the root offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Chain.Detector (joint)
open Scaling


variable {I : Type} [Fintype I] {ν : Grid.Law}
    {n k : ℕ} {h M : ℝ} {T : Grid.Table I}

def localTable (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks)
    (k n : ℕ) (h M : ℝ) (a : Site) (t : Grid.Net.Public H) :
    Grid.Table (Grid.Net.Index k M) :=
  place (Grid.Net.table W ν H k (n*h) M t) a h (position (mesh n) a) (displacement H n t)

theorem local_two (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (u : Test) :
    MemLp (report ν (localTable ν W H k n h M a t) u (h*M)) 2
      (joint ν (Grid.Net.Index k M)).toMeasure :=
  report_two hν _ a hh M _ _ u
    (strain_two (Grid.Net.regular_table W H hν hk hℓ M t) (Signal.rate_pos _)
      ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) _ _)

theorem local_integral (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (u : Test)
    (e : Grid.Net.Index k M ↪ I ⊕ Fin 2) (he : ∀ i j, e i ≠ .inr j)
    (hT : Probe.FiniteMoment ν T) (z : Spacing → Spacing) (c : ℝ) (x y : Point 2) :
    let U := Probe.extend T z (mesh n) h c x y
    let V := localTable ν W H k n h M a t
    let F := fun p => report ν V u (h*M) (Mesh.Root.Trim.restrict e p) *
      (Probe.product U p - Probe.meanProduct ν z (mesh n) h c x y)
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
      c ^ 2 * localPair ν W H k n h M u a (Probe.signalProduct z (mesh n) h x y) t := by
  intro U V F
  obtain ⟨hi, hf⟩ := Probe.ordinary_pair hT z (mesh n) h c x y e he
    (local_two hν W H hk hh hℓ M a t u)
  refine ⟨hi, hf.trans (congrArg (c ^ 2 * ·) ?_)⟩
  apply integral_congr_ae
  filter_upwards with σ
  exact congrArg (· * _) (centered_place hν _ a hh M _ _ u σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
