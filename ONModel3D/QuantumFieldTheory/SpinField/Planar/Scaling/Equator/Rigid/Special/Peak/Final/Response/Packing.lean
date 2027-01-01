module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place unmasked sensors alongside scalar holes without assuming
the signed source direction is dominated by the base source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

open Expansion (Avoids)
open Price (Paid)

theorem Probe.test (hx : Probe F P U X K) (h : Patch F P f g M)
     {ι : Type} {s : Finset ι} {q : ι → Hole}
    (ha : ∀ i ∈ s, Avoids F f g (q i))
    (hh : ∀ i ∈ s, Disjoint U (q i).guard)
    (hj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (q i).guard (q j).guard) :
    Expansion.Test F f g (bundle q s X) ((∏ i ∈ s, P.A * (q i).charge) * K * turn P M) := by
  intro t ht w hw hw'
  let G := s.biUnion fun i => (q i).guard
  obtain ⟨D,hD⟩ := F.covers_compact h.direction.compact
  let V := U ∪ (D \ G)
  let I := V ∪ G
  have hU : U ⊆ V := Finset.subset_union_left
  have hg : F.CoversField g V := by
    intro x hx z hz
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD x hx z hz,?_⟩)
    intro hw
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hw
    exact hx (ha i hi z hi' x hz).2
  have hk : Packing I V q s := by
    refine ⟨Finset.subset_union_left,fun i hi z hz =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩),?_,hj⟩
    intro i hi
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    rcases Finset.mem_union.mp hz with he | he
    · exact Finset.disjoint_left.mp (hh i hi) he hz'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨i,hi,hz'⟩)
  have he : ∀ z ∈ I, z ∉ V → F.site f z = 0 := by
    intro z hz hn
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hz).resolve_left hn)
    exact Frame.site_eq_zero h.smooth fun x hx => (ha i hi z hi' x hx).1
  let Y := fun σ => X σ * (exp (t*F.field g σ)*w (F.field g σ))
  have hc := Cloud.field_continuous h.smooth h.direction.toCompactSource
  have hY : IsBoundedObservable Y :=
    hx.bounded.mul (.of_continuous ((continuous_const.mul hc).rexp.mul (hw.comp hc)))
  have hs : DependsOn Y (V : Set Site) := by
    intro σ τ hστ
    unfold Y
    rw [hg.field_support h.smooth h.direction.toCompactSource hστ,(hx.localize.mono
      (Finset.coe_subset.mpr hU)) hστ]
  have hp : Paid I (F.site f) (bundle q s Y) ((∏ i ∈ s, P.A * (q i).charge) * (K*P.C)) := by
    refine hk.paid P.wall (Frame.site_nonneg h.smooth h.base.nonneg) he hY hs ?_
    intro W hW
    have hu : Packing W V q s :=
      ⟨hk.inside.trans hW,fun i hi => (hk.room i hi).trans hW,hk.clear,hk.apart⟩
    have ht' := h.control h.base h.direction le_rfl (hg.mono hu.subset)
    refine hx.price (hU.trans hu.subset) ht' (fun hr h' =>
      P.sensor.window rfl hr.smooth (by linarith only [hr.radius,hr.room,hr.small,h.smooth])
        hr.large hr.sensor_size h.base h') Y hY (fun σ => ?_)
    unfold Y
    rw [abs_mul,abs_mul,abs_exp]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (exp_pos _).le (hw' _)).trans
      (exp_le_exp.mpr ?_)) (abs_nonneg _)
    exact (le_abs_self _).trans_eq (by rw [abs_mul,ht,one_mul])
  rw [turn,← mul_assoc]
  rw [← mul_assoc] at hp
  refine le_trans (le_of_eq (congrArg abs ?_)) (h.raw_bound hp)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,bundle,Y,
    Expansion.weight h.smooth h.base.toCompactSource h.direction.toCompactSource]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
