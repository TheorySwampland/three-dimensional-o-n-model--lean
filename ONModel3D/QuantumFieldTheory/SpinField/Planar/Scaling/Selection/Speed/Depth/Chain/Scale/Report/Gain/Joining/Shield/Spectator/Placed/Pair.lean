module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Replace
import Mathlib.Tactic.Linarith

/-! Pair two diagrams in the same cube before choosing which slots of the cube are occupied. The price estimate uses their common diameter alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery (Exterior Outside)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Valid)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Mark.Tree (nodes nodes_join mem_nodes)
open Network.Flow.Slot (Mass Local)
open Precision
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    {L : Layout F u v n} {H : Layout F q u k}
    {D : Set Item} {W : Flow.Family}

open Slot (price price_pos)
open Letter.Period.Magnetic.Initial (swap Good Polynomial Admissible)
open Letter.Period.Magnetic.Initial.Window (integrate encoded)
open QFTInfra.Foundation (Config)
variable (hA : 1 ≤ F.protect) (hv : v < 1/2) (θ : Wide) (o : F.Tables)

open QFTInfra.Foundation (radius)
open Current.Multiple (radius_le_norm)

include hA hv in
theorem pair_load (x y : Slot.Local F v) :
    |(Slot.price F θ.val x.val * Slot.price F θ.val y.val)⁻¹| *
      load F.ratio.val F.cost θ.val (Flow.join x.val y.val) ≤ 1 := by
  let w := Flow.join x.val y.val
  have hh (i : Fin w.1) :
      ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val < v := by
    cases i using Fin.addCases with
    | left i => simpa only [w,Flow.join,Fin.append_left] using x.property.2.2 i
    | right i => simpa only [w,Flow.join,Fin.append_right] using y.property.2.2 i
  have hb (i : Fin w.1) := mul_pos (one_pos.trans_le hA) ((w.2 i).last_pos F.ratio_ge)
  have hd : breadth F.ratio.val w.2 ≤ 2 := by
    refine breadth_le (by norm_num) (fun i => ?_) fun i j => ?_
    · have h := le_mul_of_one_le_left ((w.2 i).last_pos F.ratio_ge).le hA
      linarith only [hh i,h,hv,norm_nonneg (w.2 i).center]
    have h := radius_le_norm ((w.2 i).center - (w.2 j).center)
    linarith only [hh i,hh j,hb i,hb j,h,hv,norm_sub_le (w.2 i).center (w.2 j).center]
  have hp := mul_pos (price_pos F θ.val x.val) (price_pos F θ.val y.val)
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  refine le_trans ?_ (Slot.price_join F θ.nonneg x.val y.val)
  have hg : gaps w.2 (breadth F.ratio.val w.2) ≤ gaps w.2 2 :=
    omega_mono (fun i => Item.first_pos _) hd
  change load _ _ _ w ≤ Slot.price F θ.val w
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ θ.nonneg)) (F.diagram.pos w).le
  rw [expense,Slot.size,Fintype.card_fin]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (gapRate_pos _).le)

def site : Flow.Site F.ratio.val F.cost 1 (Slot.Local F v × Slot.Local F v) where
  width _ := θ.width
  family p := Flow.join p.1.val p.2.val
  factor p := (Slot.price F θ.val p.1.val * Slot.price F θ.val p.2.val)⁻¹
  width_measurable := measurable_const
  family_measurable := measurable_join.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))
  factor_measurable := ((((Slot.measurable_price F θ.val).comp
    (measurable_subtypeVal.comp measurable_fst)).mul
    ((Slot.measurable_price F θ.val).comp (measurable_subtypeVal.comp measurable_snd)))).inv
  positive _ := θ.nonneg
  nonneg := zero_le_one
  pays p := pair_load hA hv θ p.1 p.2

def pair : Table.Map (Slot.Local F v × Slot.Local F v) :=
  (site hA hv θ).read F.ratio.property F.cost_pos F.period_pos o

theorem slice (x : Slot.Local F v) :
    N.slice x (pair hA hv θ o) = (Slot.price F θ.val x.val)⁻¹ •
        Slot.readAt hA hv θ x.val o (F.slice o θ.width) := by
  apply Table.ext
  intro y
  rw [N.slice_apply,pair,Flow.Site.read_apply]
  change (Slot.price F θ.val x.val * Slot.price F θ.val y.val)⁻¹ * _ =
    (Slot.price F θ.val x.val)⁻¹ * Slot.readAt hA hv θ x.val o (F.slice o θ.width) y
  rw [Slot.readAt,F.put_slice,Flow.Site.read_apply]
  dsimp only [Slot.readSite]
  rw [mul_inv,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
