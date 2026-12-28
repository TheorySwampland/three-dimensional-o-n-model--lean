module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Labels

/-! Exact matching of an ordinary Palm table with the local crop of
the fully marked report. All magnetic labels lie outside its range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Root (Contains localTable local_position local_channel)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site}
    {k n m : ℕ} {h M Q : ℝ} {x : Fin m → Point 2}

def labels (m : ℕ) (f : Contains k M Q i) :
    Grid.Net.Index k M ↪ Grid.Net.Index k Q ⊕ Fin m where
  toFun j := .inl ⟨i + j.val, f j⟩
  inj' := fun _ _ he => Subtype.ext (add_left_cancel (congrArg Subtype.val (Sum.inl.inj he)))

theorem labels_near (m : ℕ) (f : Contains N.k M Q i)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length b = n * h) (hM : 1 ≤ M)
    (j : Grid.Net.Index N.k Q)
    (hd : Interaction.radius ((mesh n).val • N.point w (b,j.val) -
      (mesh n).val • N.point w (b,i)) ≤ 100 * (h * M)) :
    Sum.inl j ∈ Set.range (labels m f) := by
  obtain ⟨u, hu⟩ := f.near hn hh hℓ hM (w := w) j hd
  exact ⟨u, congrArg Sum.inl (Sum.inl.inj hu)⟩

theorem trim (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length b = n * h) (hM : 1 ≤ M)
    (hi : i ∈ N.single w a b) (f : Contains N.k M Q i)
    (hf : ∀ j, 100 * (h * M) < Interaction.radius (x j - (mesh n).val • N.point w (b,i))) :
    Trim {table N b w W ν z n h Q x with root := .inl f.index}
      (localTable ν W (Grid.heights N.k N.D) N.k n h M a (N.cellRecord b a (w,i)))
      (labels m f) (100 * (h * M)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Sum.inl (Subtype.ext (add_zero i).symm)
  · exact fun j => local_position ν W hn hℓ hi j
  · exact fun j g => funext (local_channel ν W hℓ hM hi j none g)
  · exact fun j d g => funext fun σ => congrArg (Chain.cost h⁻¹ d * ·)
      (local_channel ν W hℓ hM hi j (some d) g σ)
  rintro (j|j) hd
  · exact labels_near m f hn hh hℓ hM (w := w) j hd
  · exact False.elim ((hf j).not_ge hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
