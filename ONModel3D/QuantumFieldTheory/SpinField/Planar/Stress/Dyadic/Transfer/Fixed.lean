module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Average

/-! Pass from the two height layers with fixed index types to the
actual pair obtained by refreshing the random mesh. Distances and
derivatives used in a long tuple do not depend on its root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    {ω : Sample} {k : Label} {n : ℕ} {E : ℝ}

private def old (k : Label) (S : Finset Label) : ↥S ↪ ↥(insert k S) :=
  ⟨fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun j : ↥(insert k S) => j.val) h)⟩

private theorem recentered_long {I K : Type} [Fintype I] [Fintype K]
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {M : ℝ} {j : I} {s : K}
    (h : Chain.LongChange (Grid.recenter T j) (Grid.recenter U s) e ν M n E) :
    Chain.LongChange T U e ν M n E := by
  constructor
  · intro i hi hd
    exact h.added i hi (by simpa only [Grid.recenter, Chain.close, add_sub_add_right_eq_sub]
      using hd)
  intro i hi hd
  exact h.retained i hi (by simpa only [Grid.recenter, Chain.close, add_sub_add_right_eq_sub]
    using hd)

private theorem fixed_long {S : Finset Label} (hs : N.patch ω k = S)
    {s : ↥(insert k S)} {t : ↥S}
    (h : Chain.LongChange (N.row W ν r ω k (insert k S) s)
      (N.row W ν r ω k S t) (old k S) ν (N.depth k.1) n E) :
    Chain.LongChange (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) n E := by
  subst S
  have hh := recentered_long ν h
  exact ⟨hh.added, hh.retained⟩

theorem refreshed_long (s : ↥(N.enlarged ω k)) (t : ↥(N.patch ω k)) (η : Height.Label)
    (h : Chain.LongChange (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s η)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t η)
      (N.oldEntry ω k) ν (N.depth k.1) n E) :
    let z := replaceHeight (!k.1) ω η
    Chain.LongChange (N.largeTable W ν r z k) (N.patchTable W ν r z k)
      (N.oldEntry z k) ν (N.depth k.1) n E := by
  rw [← N.row_replaceHeight, ← N.row_replaceHeight] at h
  exact N.fixed_long W ν r (N.patch_replaceHeight (!k.1) ω η k) (s := s) (t := t) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
