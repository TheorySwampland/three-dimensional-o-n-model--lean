module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the magnetic perturbation as an exterior observation after projecting the holes. This permits a power series at the empty end of a positive segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Price (Packing bundle)
open Expansion (Avoids)

theorem Window.raw_bound (h : Window F P f g M) {I : Finset Site} {Y : Observable}
    (hp : Paid I (F.site f) Y N) : |Expansion.raw F f Y| ≤ N*M := by
  have hm := zero_lt_one.trans_le (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  have he := Frame.paid_mean P.free h.smooth h.base.toCompactSource h.base.nonneg hp
  change |Expansion.raw F f Y / F.mass f| ≤ N at he
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm] at he
  exact he.trans (mul_le_mul_of_nonneg_left h.bounded hp.nonneg)

theorem Window.test (h : Window F P f g M) {ι : Type} {s : Finset ι} {q : ι → Hole}
    (ha : ∀ i ∈ s, Avoids F f g (q i))
    (hj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (q i).guard (q j).guard) :
    Expansion.Test F f g (bundle q s 1) ((∏ i ∈ s, P.A * (q i).charge) * turn P M) := by
  intro t ht w hw hw'
  let G := s.biUnion fun i => (q i).guard
  obtain ⟨D,hD⟩ := F.covers_compact h.direction.compact
  let U := D \ G
  let I := U ∪ G
  have hg : F.CoversField g U := by
    intro x hx z hz
    refine Finset.mem_sdiff.mpr ⟨hD x hx z hz,?_⟩
    intro he
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp he
    exact hx (ha i hi z hi' x hz).2
  have hk : Packing I U q s := by
    refine ⟨Finset.subset_union_left,fun i hi z hz =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩),?_,hj⟩
    intro i hi
    exact Finset.disjoint_left.mpr fun _ hz hz' => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_biUnion.mpr ⟨i,hi,hz'⟩)
  have he : ∀ z ∈ I, z ∉ U → F.site f z = 0 := by
    intro z hz hn
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hz).resolve_left hn)
    exact Frame.site_eq_zero h.smooth fun x hx => (ha i hi z hi' x hx).1
  let Y (σ) := exp (t*F.field g σ)*w (F.field g σ)
  have hc := Cloud.field_continuous h.smooth h.direction.toCompactSource
  have hY : IsBoundedObservable Y :=
    .of_continuous ((continuous_const.mul hc).rexp.mul (hw.comp hc))
  have hs : DependsOn Y (U : Set Site) := by
    intro σ τ hστ
    unfold Y
    rw [hg.field_support h.smooth h.direction.toCompactSource hστ]
  have hp : Paid I (F.site f) (bundle q s Y) ((∏ i ∈ s, P.A * (q i).charge) * P.C) := by
    refine hk.paid P.wall (Frame.site_nonneg h.smooth h.base.nonneg) he hY hs ?_
    intro W hW
    have hu : Packing W U q s :=
      ⟨hk.inside.trans hW,fun i hi => (hk.room i hi).trans hW,hk.clear,hk.apart⟩
    exact h.envelope (hg.mono hu.subset) ht.le hw hw'
  rw [turn,← mul_assoc]
  refine le_trans (le_of_eq (congrArg abs ?_)) (h.raw_bound hp)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply,Function.comp_apply,bundle,Y,Pi.one_apply,
    Expansion.weight h.smooth h.base.toCompactSource h.direction.toCompactSource]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
