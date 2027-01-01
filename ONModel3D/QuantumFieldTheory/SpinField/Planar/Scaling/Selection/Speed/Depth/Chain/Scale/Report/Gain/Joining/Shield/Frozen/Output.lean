module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Cluster

/-! Express the weighted summand on its actual parent support and keep the individual choice price outside the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen

open Finset Network Network.Flow Acceleration
open Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ}
    {X Z : Finset Site} {D V T : Finset (Finset Site)}

open Slot (Mass)
open Turn.Draw (Marked Mark choices mem_choices Choice assemble)
open Acceleration.Cluster (Scheme site castMap)
open Acceleration.Register (Packet)
variable {q H δ : ℝ} {m a : ℕ} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (P : Mass F u →L[ℝ] Mass F u)

def contribution (i : ↥(choices m H S X)) (x : Row F u r) : Space F u r X :=
  let h := (mem_choices.mp i.property).2
  cast (congrArg (Space F u r) h.2) (product g η P h.1.1 i.val.2 x)

theorem contribution_local (i : ↥(choices m H S X)) {x y : Row F u r}
    (he : ∀ Z ∈ i.val.1, x Z = y Z) :
    contribution g η P i x = contribution g η P i y :=
  congrArg (cast (congrArg (Space F u r) (mem_choices.mp i.property).2.2)) (product_local g η P (mem_choices.mp i.property).2.1.1 i.val.2 he)

theorem contribution_measured (hP : Stable P) (i : ↥(choices m H S X))
    (x : Row F u r) (hZ : Z ∈ i.val.1)
    {f : Space F u r X → ℝ} (hf : Tested f) :
    Tested (fun M => f (contribution g η P i (update x Z M))) := by
  obtain ⟨_,hc,he⟩ := mem_choices.mp i.property
  suffices ∀ X' (e : Turn.Draw.output m i.val.2 = X')
      (f : Space F u r X' → ℝ), Tested f →
        Tested (fun M => f (cast (congrArg (Space F u r) e)
          (product g η P hc.1 i.val.2 (update x Z M)))) from
    this X he f hf
  rintro _ rfl f hf
  exact product_measured g η P hP _ _ _ hZ hf

def rows (c : Choice m H S T) (x : Row F u r) : Row F u r :=
  fun X => if h : X ∈ T then contribution g η P (c ⟨X,h⟩) x else 0

theorem rows_apply (c : Choice m H S T) (x : Row F u r) (i : ↥T) :
    rows g η P c x i.val = contribution g η P (c i) x := by
  rw [rows,dite_eq_left i.property]

theorem rows_local (c : Choice m H S T) {x y : Row F u r}
    (he : ∀ Z ∈ assemble c, x Z = y Z) : rows g η P c x = rows g η P c y := by
  funext X
  unfold rows
  split
  · exact contribution_local g η P _ (fun Z hZ => he Z (Turn.Draw.mem_assemble.mpr ⟨_,hZ⟩))
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
end
