module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Next

/-! On the degree-one slice the marked choices are exactly the ordinary children with their full weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Marked Mark output choices mem_choices Covers)
open Letter.Period.Magnetic.Packing (Grid)
open Cluster (child child_output child_mem child_injective)
variable (x : Bundle.Pair F u r)

def single (q : ℝ) (Y : Finset Site) (D : Finset (Finset Site)) :=
  if h : Register.Cluster m H D ∧ Register.output m D = Y ∧ size D = 1 then
    Raise.part g η q x h.1 h.2.1
  else 0

theorem single_zero (q : ℝ) (hY : Y.card ≠ 1) (D : Finset (Finset Site)) :
    single g η x q Y D = 0 := by
  rw [single]
  refine dite_eq_right fun h => hY ?_
  rw [← h.2.1]
  exact (Raise.one_counts g h.1 h.2.2).2

theorem single_child (q : ℝ) (y : Site) (i : Grid m) :
    single g η x q {y} (child y i) =
      Raise.part g η q x (Register.mem_fiber.mp (child_mem g y i)).1 (child_output y i) := by
  have he := Register.mem_fiber.mp (child_mem g y i)
  rw [single,dite_eq_left (And.intro he.1 (And.intro (child_output y i) he.2.2))]

include g in
theorem single_fiber {y : Site} (hc : Covers m H {y} S) :
    (choices m H S {y}).filter (fun e => size e.1 = 1) = Draw.fiber m H y 1 := by
  ext e
  rw [mem_filter,mem_choices,Draw.mem_fiber]
  constructor
  · rintro ⟨⟨_,hp,he⟩,hs⟩
    exact ⟨hp,he.symm ▸ mem_singleton_self y,hs⟩
  rintro ⟨hp,he,hs⟩
  have ht : output m e.2 = {y} := by
    have hm := Draw.output_card e.2 hp.1 g.nonneg g.large
    have hn := Cluster.size_lower hp.1
    obtain ⟨z,hz⟩ := card_eq_one.mp
      (show (output m e.2).card = 1 by have := card_pos.mpr hp.2.1; omega)
    rw [hz] at he
    rw [hz,mem_singleton.mp he]
  exact ⟨⟨hc e hp ht,hp,ht⟩,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
