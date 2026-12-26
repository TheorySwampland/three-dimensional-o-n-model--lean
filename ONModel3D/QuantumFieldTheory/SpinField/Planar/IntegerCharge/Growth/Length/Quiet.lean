module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Cone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Retention
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Final

/-! A family of scales with vanishing local fourth deficits gives
the long interval estimate. Only the dyadic outer endpoint of the
interval has to belong to the family. The same window depth works
for every record slope and every subsequence of prefixes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian
open NonGaussian.Long.Profile

variable {ν : History.State} {η : ℝ} {P : ℕ → Prop}
    {a : ℕ → ℕ}

private theorem followed (hν : IsFreeBoundaryState betaChi ν) {B M : ℕ}
    (hB : Bridge.Prediction.Shrink ν B) (hM : 16 ≤ M) (hBM : B*16 ≤ M)
    (hη : 0 < η) (hη' : η < 1/8) (hs : Scope ν η P) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 3 ∧ Long.Cone.Close.FollowedOn ν η M p P := by
  obtain ⟨p,C,hp,hp',hC,hb⟩ := hs.bounds
  have hp₀ : 0 ≤ p := by linarith only [hp,hη']
  have hw : ∀ᶠ i : ℕ in atTop, P i →
      NearLeg.width ν p i ≤ C * Qualification.amplitude ν (2^i) := by
    filter_upwards [hb 0] with i hi hr
    simpa only [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using
      (hi hr 0 le_rfl).charged
  exact ⟨p,hp₀,hp',Long.Cone.Order.followed_on hν hη hη' hp₀ hp' hM hB hBM hC.le hw
    (Long.Cone.Local.supplied_of_calm_on hν hs hη hη' hp₀ hp' hM hB hBM hC.le hw
      (Long.Cone.Calm.still_free_on hν hs hη)
      (Long.Cone.Calm.ways_state_on hν hs hη hη' hp₀ hp' hC.le hM hB hBM hw))⟩

theorem state (hν : IsFreeBoundaryState betaChi ν) :
    ∃ M : ℕ, ∀ {η : ℝ} {P : ℕ → Prop}, 0 < η → η < 1/8 → Scope ν η P →
      ∃ p : ℝ, 0 ≤ p ∧ p < 3 ∧ Long.Cone.State.StateOn ν η M p P := by
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  obtain ⟨L,hf⟩ := Long.Cone.Full.full hν
  let M := max (max 16 (B*16)) L
  have hM : 16 ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hBM : B*16 ≤ M := (le_max_right ..).trans (le_max_left ..)
  refine ⟨M,fun hη hη' hs => ?_⟩
  obtain ⟨p,hp,hp',r,ha,hr⟩ := followed hν hB hM hBM hη hη' hs
  refine ⟨p,hp,hp',Long.Cone.Close.state_limit_on (M := M) ha hν hη hη' (by omega) ?_⟩
  intro v hj hv U hu S hS hw he
  obtain ⟨α,hα,hb,h₀,k,hE,hC,hF,hI⟩ := hr v hj hv U hu S hS hw he
  exact ⟨α,hα,hb,h₀,k,hE,hC,(hf M (le_max_right ..) _ hη hη' v hj U
    inferInstance hu S hS α hα h₀ k hE hC hF hI).1⟩

theorem all_long (hν : IsFreeBoundaryState betaChi ν) (ha : Prefix ν a) (hw : Poor ν a) :
    ∀ᶠ K : ℝ in atTop, Retention ν a K := by
  obtain ⟨M,hm⟩ := state hν
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  filter_upwards [cone hν M, eventually_ge_atTop 8,
    eventually_ge_atTop ((↑(B*16:ℕ):ℝ)+1)] with K hK hk hk'
  refine retention hν ha hk hB hk' ?_
  intro η hη hη'
  obtain ⟨P,b,hb,hskip,hs⟩ := Length.select hν ha hw hη hη'
  obtain ⟨p,hp,hp',hl⟩ := hm hη hη' hs
  exact ⟨P,b,hb,hskip,hK hη hη' hs hp hp' hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
