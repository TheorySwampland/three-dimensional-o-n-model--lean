module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar

/-! Rescale the complete centered limb and its inverse Gram in one coordinate system. The original time of the innermost sensor is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network
open Network.Flow (Frame Sphere Tuning)
open Network.Flow.Mark (Book Space Leg token)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest nearest_add)
open Lag.Puncture
open Density.Graph
open WordJet (Direction)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone}
    {d r : Spacing} {z : Site} {x : Point 2} {j : ℕ}

open Density.Graph.Exterior.Measured
open Density.Graph.Exterior.Measured.Gram (localize position)
open Network.Flow.Mark (affine word affine_pattern)
open Reconcile.Dynamic (dual)
open Density.Graph.Limb (piece)

theorem shift_sink (F : Frame κ) (g q : Sphere) (n : ℕ) :
    position g (F.sink n q) = F.sink n (position g q) :=
  Gram.resized g q _

variable [Fintype κ] [DecidableEq κ]
    (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)

theorem shift_piece (n : ℕ) (i : Fin F.ends.count) :
    affine Direction g (piece b F (localize L g) q n i) =
      piece b F L (position g q) n i := by
  unfold piece
  rw [← Touch.through_apply F,Gram.marked,shift_sink,Touch.through_apply]
  rw [← affine_pattern Direction (F.sink (n+1) q),Gram.compose,shift_sink,affine_pattern]

theorem shift_current (n : ℕ) (i : κ) :
    affine Direction g (Limb.current b F (localize L g) q n i) =
      Limb.current b F L (position g q) n i := by
  simp only [Limb.current,map_smul,map_sum,map_sub,map_one,Gram.localize_apply,Gram.inverse,
    shift_piece,shift_sink]

def localSphere (F : Frame κ) (u v : ℤ) (x : Point 2) : Sphere :=
  ((F.tone u).val⁻¹ • x,F.tone (v-u))

omit [Fintype κ] [DecidableEq κ] in
theorem local_position (y x : Point 2) (u v : ℤ) :
    position (y,F.tone u) (localSphere F u v x) = (y+x,F.tone v) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change y + (F.tone u).val • ((F.tone u).val⁻¹ • x) = _
    rw [smul_inv_smul₀ (F.tone u).property.ne']
  change F.period^u * F.period^(v-u) = F.period^v
  rw [← zpow_add₀ F.period_pos.ne',show u+(v-u) = v by omega]

omit [Fintype κ] [DecidableEq κ] in
theorem affine_unit (y : Point 2) (r u : Spacing) (i : Fin 2) :
    affine Direction (y,r) (pair 0 (F.tone 0) u i) = pair y r (r*u) i := by
  have he : r.val • Tile.axis (F.tone 0).val = Tile.axis r.val := by
    funext k
    change r.val * (Pi.single 0 (F.period^(0:ℤ)) : Point 2) k = (Pi.single 0 r.val : Point 2) k
    by_cases hk : k = 0
    · subst k
      rw [Pi.single_eq_same,Pi.single_eq_same,zpow_zero,mul_one]
    rw [Pi.single_eq_of_ne hk,Pi.single_eq_of_ne hk,mul_zero]
  simp only [pair,map_mul,Flow.Mark.affine_token,Flow.Mark.placeLeg,
    smul_zero,add_zero,zero_add,he]

theorem local_read (y x : Point 2) (u v : ℤ) (r : Spacing) (i : Fin 2) (l : ℕ) (c : κ) :
    L (pair y (F.tone u) (F.tone u*r) i * Limb.current b F L (y+x,F.tone v) l c) =
      localize L (y,F.tone u) (pair 0 (F.tone 0) r i *
        Limb.current b F (localize L (y,F.tone u)) (localSphere F u v x) l c) := by
  rw [Gram.localize_apply,map_mul (affine Direction (y,F.tone u)),affine_unit,shift_current,local_position]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
