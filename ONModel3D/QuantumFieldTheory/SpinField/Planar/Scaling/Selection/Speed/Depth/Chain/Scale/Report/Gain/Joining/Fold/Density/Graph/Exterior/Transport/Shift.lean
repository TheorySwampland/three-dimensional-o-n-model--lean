module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Affine

/-! Translate the true template and the insertion location together before rounding. This preserves the lattice labels, the normalizing units and the full signed coefficient, including for repeated letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network Critical
open WordJet (Direction)
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book Leg placeLeg affine)
open QFTInfra.Foundation (Point radius)
open Graph.Exterior.Measured
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {g : Sphere}
    {c : Option (Fin F.ends.count)} {j : ℕ} {z : Point 2}
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s J : ℕ) (x y : X) (g : Sphere)

theorem location (a : Spacing) (q : Leg) :
    Input.location a g.1 (placeLeg g q) =
      Input.location a 0 (placeLeg (0,g.2) q) := by
  simp only [Input.location,placeLeg,add_sub_cancel_left,zero_add,sub_zero]

theorem support (a : Spacing) (w : Multiset Leg) :
    Input.support a g.1 (w.map (placeLeg g)) =
      Input.support a 0 (w.map (placeLeg (0,g.2))) := by
  simp only [Input.support,Multiset.map_map]
  exact congrArg Multiset.toFinset (Multiset.map_congr rfl fun q _ => location g a q)

omit [Fintype A] in
theorem label (a : Spacing) (w : Multiset Leg) (S : Finset Site) :
    Input.letters mark a g.1 (w.map (placeLeg g)) S =
      Input.letters mark a 0 (w.map (placeLeg (0,g.2))) S := by
  funext z
  simp only [Input.letters,Multiset.map_map,Function.comp_def,Input.location,placeLeg,
    add_sub_cancel_left,zero_add,sub_zero]

theorem product (w : Multiset Leg) (c : Site) :
    Input.product F mark U V s J x y g (w.map (placeLeg g)) c =
      Input.product F mark U V s J x y (0,g.2) (w.map (placeLeg (0,g.2))) c := by
  dsimp only [Input.product]
  rw [support,label]
  simp only [Multiset.map_map,Function.comp_def,placeLeg]

theorem site (c : Site) (Y : Space Direction) :
    Input.site F mark U V s J x y g c (affine Direction g Y) =
      Input.site F mark U V s J x y (0,g.2) c (affine Direction (0,g.2) Y) := by
  induction Y using AddMonoidAlgebra.induction_on with
  | of w =>
    change Input.site F mark U V s J x y g c
      (affine Direction g (AddMonoidAlgebra.single w 1)) =
      Input.site F mark U V s J x y (0,g.2) c
        (affine Direction (0,g.2) (AddMonoidAlgebra.single w 1))
    simp only [Flow.Mark.affine_single,Input.site,Cut.Free.functional_single,product]
  | add Y Z hY hZ => rw [map_add,map_add,map_add,map_add,hY,hZ]
  | smul r Y h => rw [map_smul,map_smul,map_smul,map_smul,h]

theorem signed (Y : Space Direction) (i : ℕ) (z : Point 2) :
    Input.signed F mark U V s J x y g (affine Direction g Y) i (g.1 + g.2.val • z) =
      Input.signed F mark U V s J x y (0,g.2) (affine Direction (0,g.2) Y) i (g.2.val • z) := by
  rw [Input.signed,site,Input.signed]
  simp only [Lag.Puncture.Tile.address,add_sub_cancel_left,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport
end
