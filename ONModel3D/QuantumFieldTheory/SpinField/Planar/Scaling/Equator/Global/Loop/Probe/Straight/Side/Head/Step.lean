module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Cost

/-! Peel off one angular sector at a time, charging only the first
hard cut that covers that sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

theorem step (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hz : exp z ≤ 1/2000000) (j : ℕ) (t : ℝ) :
    smallCharge S (2*opening z j) t ≤ smallCharge S (2*opening z (j+1)) t +
      (1/2:ℝ)^(j+1) * slope S (opening z (j+1)/2) t ∧
    smallCharge S (2*opening z j) t ≤ (1/2:ℝ)^(j+1) * slope S 0 t := by
  let f := Inner.fullCharge S (exp t)
  let a := opening z j / 2
  let b := opening z (j+1) / 2
  let J := Ioc 0 a
  have h₁ := (Potential.opening_valid hz).valid j
  have h₂ := (Potential.opening_valid hz).valid (j+1)
  have hb : 2*opening z j ∈ Ioc (0:ℝ) (1/1000000) := by
    constructor <;> linarith only [h₁.1,h₁.2]
  have h₃ : 0 < b := half_pos h₂.1
  have h₄ : b ≤ a := div_le_div_of_nonneg_right
    ((Potential.opening_valid hz).order (Nat.le_succ j)) zero_le_two
  have h₅ : a ≤ 1 := by unfold a; linarith only [h₁.2]
  have hn : ∀ θ ∈ J, 0 ≤ f θ := fun _ hθ => charge_nonneg hs (exp_pos _)
    ⟨hθ.1,hθ.2.trans_lt (h₅.trans_lt (by linarith only [pi_gt_three]))⟩
  have hi : IntegrableOn f J := charge_integrable hs _ _
  have hj : IntegrableOn (fun θ => Sector.growth θ * f θ) J :=
    Sector.growth_integrable h₅ (Inner.measurable_fullCharge S _) hi hn
  have hk (d : ℝ) (hd : 0 ≤ d) :
      (∫ θ in Ioc d a, Sector.growth θ * f θ) ≤ (1/2:ℝ)^(j+1) * slope S d t := by
    have hs' : J ∩ Ioi d = Ioc d a := by
      ext θ
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hd.trans_lt h.1,h.2⟩,h.1⟩⟩
    have he := paid hs hf hb t hd
    rw [setIntegral_indicator measurableSet_Ioi,show 2*opening z j/4 = a by unfold a; ring,hs'] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    rw [← integral_const_mul]
    have hm : Ioc d a ⊆ J := Ioc_subset_Ioc_left hd
    refine setIntegral_mono_on (hj.mono_set hm) ((hi.mono_set hm).const_mul _)
      measurableSet_Ioc ?_
    exact fun θ hθ => mul_le_mul_of_nonneg_right
      (decay hz j (hd.trans_lt hθ.1) hθ.2) (hn _ (hm hθ))
  rw [smallCharge,smallCharge,show 2*opening z j/4 = a by unfold a; ring,
    show 2*opening z (j+1)/4 = b by unfold b; ring]
  refine ⟨?_,hk 0 le_rfl⟩
  have hd : Disjoint (Ioc 0 b) (Ioc b a) := disjoint_left.mpr fun _ hu hv => hv.1.not_ge hu.2
  have he := setIntegral_union hd measurableSet_Ioc (hj.mono_set (Ioc_subset_Ioc_right h₄))
    (hj.mono_set (Ioc_subset_Ioc_left h₃.le))
  rw [Ioc_union_Ioc_eq_Ioc h₃.le h₄] at he
  rw [he]
  exact add_le_add le_rfl (hk b h₃.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end
