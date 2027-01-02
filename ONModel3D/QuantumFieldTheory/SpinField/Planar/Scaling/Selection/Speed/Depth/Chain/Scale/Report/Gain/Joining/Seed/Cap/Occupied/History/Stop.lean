module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Start with the vacuum and remove the recorded sites at the final exterior radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Projection.Registration (Model position pool_point pool_initial pool_length pool_count)
open Spherical.Projection.Registration.Patch (pair union)
open Real (exp)
variable {κ : Type} {F : Frame κ} {M : Model F} {ζ : ℝ}

namespace Cloud

variable {a b : Cloud} {g h : Graph} {A : ℝ}

open Spherical.Projection.Registration (vacuum)

theorem vacant (M : Model F) (hζ : 0 < ζ) (e : a.cost D ≤ A) :
    price M ζ D a vacuum ≤ exp (ζ*(1+gapRate F.ratio.val*A)) := by
  have he : (a.add (actual vacuum)).cost D ≤ a.cost D := by
    apply dominate
    rintro (i|i)
    · exact a.member i
    exact Fin.elim0 i
  have hc : Network.Flow.count vacuum.word.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [price,amount,hc,show vacuum.word.1 = 0 from rfl,Nat.cast_zero,pow_zero,pow_zero,
    one_mul,one_mul,add_zero,add_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he.trans e) (gapRate_pos _).le)) hζ.le)

def final (F : Frame κ) (ζ L : ℝ) := exp (ζ * gapRate F.ratio.val *
  (area.real univ * (L^3)⁻¹))

theorem stop (M : Model F) (hζ : 0 < ζ) (hL : 0 < L) (a : Cloud) (R : ℝ) (g : Graph) :
    (Lens.light M ζ hζ).price R g ≤ final F ζ L * price M ζ (min R L) a g := by
  have ht : g.gap R ≤ g.gap (min R L) + area.real univ * (L^3)⁻¹ := by
    rcases le_total L R with h|h
    · rw [min_eq_right h]
      exact Belt.increase g hL h
    rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (by positivity))
  have he : g.gap (min R L) ≤ (a.add (actual g)).cost (min R L) :=
    (actual g).dominate _ (fun i => ((actual g).member i).second a) _
  have hh := mul_le_mul_of_nonneg_left (ht.trans (add_le_add he le_rfl))
    (mul_pos hζ (gapRate_pos F.ratio.val)).le
  have hc := M.cost_pos
  have hm := M.mark_pos
  change M.cost^g.word.1 * M.mark^Network.Flow.count g.word.2 *
    exp (ζ * Model.extent F g R) ≤ _
  rw [final,price,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold amount Model.extent
  linarith only [hh]

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
