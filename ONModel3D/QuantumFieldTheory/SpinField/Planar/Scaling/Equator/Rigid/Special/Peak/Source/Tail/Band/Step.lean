module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A distant annulus restores the background on the guard before paying its charge. The gain in the source volume cancels the inverse cube of the prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}


namespace Band

open QFTInfra.LatticeMaximalCorrelation (shift)
open Stress.Fixed
variable {Y : Observable}

def Guard (F : Frame) (u : ℝ) (Y : Observable) (P : ℝ) :=
  5 ≤ Count.inner (exp F.t) u ∧ IsBoundedObservable Y ∧
  DependsOn Y (box (Count.inner (exp F.t) u) : Set Site) ∧
  prediction Y (Count.inner (exp F.t) u)*(max 1 u)^3 ≤ P

theorem fits (hρ : F.ρ + exp (-F.t) ≤ u/2) (hu : 0 < u) (q : Hole)
    (hn : q.n = Count.inner (exp F.t) u) : F.Fits q u := by
  have he := Nat.floor_le (show 0 ≤ u/64*exp F.t by positivity)
  rw [Frame.Fits,hn,Count.inner]
  refine le_trans ?_ (add_halves u).le; refine add_le_add ?_ hρ
  rw [div_le_iff₀ (exp_pos _)]
  linarith only [he,mul_pos hu (exp_pos F.t)]

theorem step (h : Allow F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hl : 1 ≤ F.ρ * exp F.t) (hr : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (hm : Thin M f) (hM : 0 ≤ M)
    (hB : M*2^(17/4:ℝ) ≤ B) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (hR : 1 ≤ R) (hz : ‖F.position z‖ = R) (hd : 16*u ≤ R)
    (hw : Guard F u Y L) (hp : Price.Rate A) (hc : 1 ≤ C) :
    Paid (F.region z v) (F.site f)
      (F.mask u z f (shift z Y) - F.mask v z f (shift z Y))
      (A*L*C * R^(-(17/4:ℝ))) := by
  let q : Hole := ⟨z,Count.inner (exp F.t) u,Y,hw.1,hw.2.1,hw.2.2.1⟩
  have hq := fits hr hu q rfl
  have hn := hq.mono hv.1
  have he := hq.band_covers hu hv.1 f
  have hg := (hf.band F z hu hv.1).toCompactSource
  have hb := (Frame.covered_weight hρ.1 hg).sub
    (show IsBoundedObservable (1 : Observable) from .of_continuous continuous_const)
  have hsm := hρ.1
  rw [Frame.mask_difference hsm hf]
  refine Frame.mask_restore hsm hf (Frame.covers_removed hsm hl
    (by linarith only [hu,hr,hv.1,exp_pos (-F.t)] : F.ρ ≤ v) _ _) ?_
  have hh := hp.paid q (hn.inside hsm) (Frame.site_nonneg hsm (hf.blank F v z).nonneg)
    (hn.blank_zero hsm (hu.trans_le hv.1)) hb
    (fun _ _ h => congrArg (· - 1) (he.weight_support hsm hg.integrable h))
    (fun D hD => remote h ht hρ hf hm hM hB hu hv hR hz hd
      (he.mono (Finset.sdiff_subset_sdiff hD q.core_subset)))
  refine hh.mono ?_
  have hk : q.charge*(max 1 u)^3 ≤ L := hw.2.2.2
  have ha := hp.pos
  exact le_trans (le_of_eq (by ring :
    A*q.charge*(C*((max 1 u)^3*R^(-(17/4:ℝ)))) =
      A*(q.charge*(max 1 u)^3)*C*R^(-(17/4:ℝ)))) (by gcongr)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
