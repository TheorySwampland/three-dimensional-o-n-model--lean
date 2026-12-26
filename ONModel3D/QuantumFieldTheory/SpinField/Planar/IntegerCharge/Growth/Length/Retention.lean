module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Rare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Fast
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the cone bound to the retained masses after excluding the
selected scales where the saved loss grew too fast. These additional
exceptions remain rare on the same subsequence of prefixes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian Budget Threshold
open NonGaussian.Long.Profile NonGaussian.Long.Stage
open scoped Topology

theorem retention {ν : State} {a : ℕ → ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (ha : Prefix ν a) {K : ℝ} {B : ℕ} (hK : 8 ≤ K) (hB : Bridge.Prediction.Shrink ν B)
    (hK' : (↑(B*16:ℕ):ℝ)+1 ≤ K)
    (hc : ∀ η : ℝ, 0 < η → η < 1/8 → ∃ (P : ℕ → Prop) (b : ℕ → ℕ),
      StrictMono b ∧ Skips ν η (a ∘ b) P ∧ Cone ν η K P) :
    Retention ν a K := by
  intro D L hD hL
  filter_upwards [eventually_short, eventually_gt_atTop 0] with n hn hn'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with η hη hη'
  change 0 < η at hη
  obtain ⟨P,b,hb,hskip,hcone⟩ := hc η hη hη'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with τ hτ hτ'
  change 0 < τ at hτ
  let ξ := τ/16
  let ε := ξ^2/4
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨V,c,hV,hc,hc',hcone⟩ := hcone D L hD hL n hn' τ hτ hτ' ξ hξ
    (by unfold ξ; linarith only [hτ])
  obtain ⟨δ,J,u,hδ,hsm,hready⟩ := guards hK hK' hn' hn hc hc' hξ
  obtain ⟨A,hA,hbound⟩ := hcone δ J hδ hsm
  obtain ⟨ρ,t,U,hρ,hr,ht,hU,hfast⟩ := History.fast hν hη hη' he
  obtain ⟨M,hM,hrate⟩ := Long.Layer.rate hν hρ hr
  obtain ⟨d,hd,hmean⟩ := Height.Local.mean hν
  have hg := (dyadic_bounds (state_of_free hν)).2
  have hfac := factor_pos (le_trans (by norm_num : (0:ℝ) ≤ 8) hK) hδ hM hV hU ρ u
  have hclose := Long.recurrence_close (boxSum_pos hν) hg
    (envelope_pos A (Real.logb 2 Critical.slidingConstant) hd).le hfac.le hξ
    (show 4*ξ ≤ τ by unfold ξ; linarith only [hτ])
    (show ε < ξ^2 by unfold ε; linarith only [sq_pos_of_pos hξ]) 4
  let Q := Slow (saved ν ρ) t
  refine ⟨δ,J,fun v => P v ∧ Q v,b,hb,hskip.slow (ha.comp hb) hρ hr ht,hδ.le,hsm,?_⟩
  filter_upwards [hready,hbound,hclose] with k hk hbk hck
  refine pass_on (P := P) (Q := Q) hk hν hB hd hρ hU.le hV.le hM hrate hg hξ.le hA.le ?_ hck hbk
  filter_upwards [hmean, eventually_ge_atTop (u+k)] with v hv hu hs ho
  exact ⟨hv (Selected.weak ho hη.le), hfast k v ((Nat.le_add_left k u).trans hu) ho hs, hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
