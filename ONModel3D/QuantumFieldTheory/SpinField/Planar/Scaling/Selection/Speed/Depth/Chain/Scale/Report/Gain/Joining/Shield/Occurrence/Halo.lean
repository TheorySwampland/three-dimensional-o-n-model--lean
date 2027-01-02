module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Recover

/-! Transport the shell correction of a selected leg with its aperture, density, and entire chain of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Acceleration.Start.Transfer.Shell (Root)
variable {a : Wide} {W P Q : Values} {y : Point 2} {d : Transfer.Vector F}
    {A : Transfer.Dual F} {L g : Table.Map ℕ} {B c : ℝ}

variable (h : Side F u r X U v) (ht : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (hm : IsPoint w m) (hl : IsPoint z l) (hi : Contact.leg z l = Contact.leg w m)
    (hW : Diamond.Natural F u r U W) (hQ : Diamond.Natural F u r U Q)
    (hL : Diamond.Linked F u r X U v B P Q)
include h ht hs hw hz he hm hl hi hW hQ hL

open Acceleration.Start.Transfer.Shell (integrand word location density)

theorem integrand_eq (a : Wide) (n : ℕ) (y : Point 2)
    (d : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) :
    integrand F T W Q d A L (((a,l,z),n),y) =
      B * integrand F T W P d A L (((a,m,w),n),y) := by
  have hiff : (((a,l,z),n),y) ∈ Transfer.Shell.domain F T ↔
      (((a,m,w),n),y) ∈ Transfer.Shell.domain F T := shells_iff F T n hi
  by_cases hy : (((a,m,w),n),y) ∈ Transfer.Shell.domain F T
  · have R := Passage.halo_input ht hs.fit hs.templates hs.small hw hm
      (show ((Contact.entry m w,n),y) ∈ F.shells T from hy)
    have S := Passage.halo_input ht hs.fit hs.templates hs.small hz hl
      (show ((Contact.entry l z,n),y) ∈ F.shells T from hiff.mpr hy)
    have hq := around_eq h hs hw hz he hm hl hi
      (show ((Contact.entry m w,n),y) ∈ F.shells T from hy)
    dsimp only at R S
    rw [hq] at S
    have hv := hL.localValue_eq hs h.remote h.part hW hQ d A L R S
      (word_added h hs.fit hw he T hm hi n)
    rw [integrand,integrand,density,density,Set.indicator_of_mem hy,
      Set.indicator_of_mem (hiff.mpr hy)]
    simp only [location,word,Transfer.Shell.root,hq,hv]
    rw [mul_left_comm]
  simp only [integrand,density,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem (mt hiff.mp hy),zero_mul,mul_zero]

theorem halo (a : Wide) (d : Transfer.Vector F) (A : Transfer.Dual F)
    (L g : Table.Map ℕ) :
    Transfer.Shell.raw F T W Q d A L g (a,l,z) =
      B * Transfer.Shell.raw F T W P d A L g (a,m,w) := by
  rw [Transfer.Shell.raw,Transfer.Shell.raw,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_left_comm B]
  refine congrArg (F.ratio.val^n * g n * ·) ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y =>
    integrand_eq h ht hs hw hz he hm hl hi hW hQ hL a n y d A L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
