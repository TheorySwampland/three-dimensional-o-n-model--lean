module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background

/-! Add one common center at the small end of a resolving wall. The near witness may belong either to the old graph or to the fixed data, and a clipped empty exterior is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}
open Set
open Network.Volume (unitVolume)

theorem cap_add (a : Cloud) (y : Space) (hd : 0 < d) :
    (a.add (Cloud.root y hd)).cost d = a.cost d := by
  unfold Cloud.cost Atlas.Gap.total
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : Atlas.Gap.cover (fun _ : Unit => y) (fun _ => d) t = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
    exact ht.2.not_ge hi
  simp only [Cloud.add,Cloud.root,Atlas.Gap.density,Atlas.Gap.mass,
    Background.cover_sum,he,union_empty]

theorem root_append (a : Cloud) (hy : ‖y‖ = 1) (hs : 0 < s)
    (i : a.I) (hi : a.height i ≤ r) (h : dist y (a.point i) ≤ r)
    (hr : s ≤ r) (hrd : r ≤ d) (hd : d ≤ 1) :
    (a.add (Cloud.root y hs)).cost d ≤ a.cost d + 16*unitVolume*(Real.log (r/s)+3) := by
  have hh := Atlas.Gap.append (p := a.point) (q := fun _ : Unit => y)
    (c := fun _ => s) a.pos i hi (fun _ => hy) (fun _ => h) hs
    (fun _ => le_rfl) hr hrd hd
  rw [Fintype.card_unit,Nat.cast_one,one_mul] at hh
  exact hh

theorem clipped_append (a : Cloud) (hy : ‖y‖ = 1) (hs : 0 < s)
    (hh : s ≤ clipped a d y) (hd : d ≤ 1) :
    (a.add (Cloud.root y hs)).cost d ≤
      a.cost d + 16*unitVolume*(Real.log (clipped a d y / s)+3) := by
  rcases (clipped_le a d y).eq_or_lt with he | he
  · rw [he]
    have hd' := (hs.trans_le hh).trans_eq he
    let b := a.add (Cloud.root y hd')
    have hl : (a.add (Cloud.root y hs)).cost d ≤ (b.add (Cloud.root y hs)).cost d := by
      refine Cloud.dominate _ _ ?_ _
      rintro (i|i)
      · exact ((a.member i).first (Cloud.root y hd')).first _
      exact ((Cloud.root y hs).member i).second _
    refine hl.trans ?_
    have hh' := root_append b hy hs (.inr ()) (r := d) le_rfl
      (show dist y y ≤ d by rw [dist_self]; exact hd'.le) (hh.trans_eq he) le_rfl hd
    exact hh'.trans_eq (congrArg (· + _) (cap_add a y hd'))
  obtain ⟨i,hi⟩ := clipped_source he
  exact root_append a hy hs i ((le_max_right ..).trans_eq hi.symm)
    ((le_max_left ..).trans_eq hi.symm) hh he.le hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
