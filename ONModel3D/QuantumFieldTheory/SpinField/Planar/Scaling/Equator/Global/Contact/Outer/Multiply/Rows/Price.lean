module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Price.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Prepared
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! The prepared price bounds every finite exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter MeasureTheory Loop.Time.Light
open Equator.Plane (Bit block layer)
open Equator.Plane.Bridge (Config)

variable {ν : ProbabilityMeasure Config} {A P : Sites} {k : ℕ → ℕ}
    {I : Type} [DecidableEq I] {a : ∀ i, Entry.Head (A i) (P i) (k i) → I} {η : ℝ}

theorem Price.exterior (h : Price (k := k) ν a η) :
    ∀ᶠ i in atTop, ∀ F : Finset Bit, Disjoint F (block (k i) (P i)) →
      Entry.left ν.toMeasure (Entry.head (A i) (P i) (k i)) (Entry.observe F) (Label.tag (a i)) ≤ η := by
  filter_upwards [h] with i hi
  intro F hF
  obtain ⟨n,hn,hN⟩ := (hi.and (Equator.Plane.Limit.eventually_layer (F.image Prod.fst))).exists
  have hMF : ∀ᶠ m in atTop, F ⊆ block m (layer n) := by
    change ∀ᶠ m in atTop, ∀ b ∈ F, b ∈ block m (layer n)
    refine (eventually_all_finset F).mpr fun b hb => ?_
    exact (eventually_gt_atTop b.2).mono fun _ hm =>
      Equator.Plane.mem_block.mpr ⟨hN (Finset.mem_image_of_mem Prod.fst hb),hm⟩
  obtain ⟨m,hm,hM⟩ := (hn.and hMF).exists
  let D := block m (layer n) \ block (k i) (P i)
  have hFD : F ⊆ D := fun _ hb =>
    Finset.mem_sdiff.mpr ⟨hM hb,Finset.disjoint_left.mp hF hb⟩
  change Entry.left ν.toMeasure (Entry.head (A i) (P i) (k i))
    (Wave.restrictBits hFD ∘ Entry.observe D) (Label.tag (a i)) ≤ η
  exact (left_coarsen ν.toMeasure _ (Entry.measurable_observe D) (Wave.restrictBits hFD) _).trans hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
