module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Payout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From one tip estimate to a full two-shoulder estimate.
The observed patch stays fixed during all enlargements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Real
variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {m : Form} {K τ q C D α ν : ℝ}

def multiplier (K τ C D : ℝ) := (4*C+64*(D*(1/inset K τ)^2))*202

theorem loss_le (hK : 0 ≤ K) (hτ : 0 < τ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hα : α ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1)
    (he : q^(1/4:ℝ) ≤ 1) :
    2*loss K τ q (q^(1/4:ℝ)) C D α ≤ multiplier K τ C D*q^(α/4) := by
  let u := q^(1/4:ℝ)
  let v := q/(u/200*u^2)
  let B := D*(1/inset K τ)^2
  have hq' := hq.1
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hi : 0 < inset K τ := by unfold inset; positivity
  have h₁ : 2*loss K τ q u C D α =
      4*C*u^α + ((512*(u/200)+32)*B)*v := by
    unfold loss B v
    field_simp
    ring
  have h₂ : (512*(u/200)+32)*B ≤ 64*B :=
    mul_le_mul_of_nonneg_right (by change u ≤ 1 at he; linarith only [he]) hb
  have h₃ := Rate.cost hα.1 hα.2 hq.1 hq.2
  change q+v+u^α ≤ _ at h₃
  rw [h₁,multiplier,mul_assoc _ 202]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hv)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 4*C+64*B by positivity))
  rw [add_mul (4*C) (64*B)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hv,hq']) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith only [hq',rpow_pos_of_pos hu α]) (by positivity))

theorem of_tip (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (hν : 0 < ν) (hg : Rim.Rate.Power (Rim.G S) (1/8) ν)
    (hα : α ∈ Ioc (0:ℝ) 1) (h : Tip S m α) : Estimate S m (α/4) := by
  intro K τ hK hτ
  obtain ⟨δ,C,hδ,hC,hc⟩ := h K τ hK hτ
  have hτ' := hτ.1
  obtain ⟨p₀,hp₀,hu⟩ := Rate.threshold
    (show 0 < min δ (min (τ/2) (1/64)) by positivity)
    (by linarith only [min_le_right δ (min (τ/2) (1/64)),min_le_right (τ/2) (1/64)])
  have ha := hα.1
  have hq : 0 < 1-(1/2:ℝ)^(α/4) :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨p₀,multiplier K τ C D/(1-(1/2:ℝ)^(α/4)),hp₀,by unfold multiplier; positivity,?_⟩
  intro c w L p f A X hp hframe hcut hx
  have hp₁ := (hu p hp.1 hp.2).2.2
  have hp₂ := (le_min_iff.mp (le_min_iff.mp hp₁).2).2
  obtain ⟨g,B,hb,hg',hfee,hw,hlim⟩ := extend hs he ht hν hg hK hτ
    ⟨hp.1,by linarith only [hp₂]⟩ hframe hcut hx
  rw [hfee]
  have heq : fee S (box c w (2*L)) X B = fee S (box c (w*2^(0:ℕ)) (2*(L*2^(0:ℕ)))) X B := by
    simp only [pow_zero,mul_one]
  rw [heq]
  refine Rate.tail hp.1 (by positivity) hlim ?_
  intro n
  have hpow : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hpl : 0 < p/2^n := div_pos hp.1 (by positivity)
  have hpu : p/2^n ≤ p := div_le_self hp.1.le hpow
  obtain ⟨hε,hm,_⟩ := hu _ hpl (hpu.trans hp.2)
  have hε' := le_min_iff.mp hε
  have hτ₁ := (le_min_iff.mp hε'.2).1
  have hq' : Gauge m K τ (w*2^n) (L*2^n) (p/2^n) ((p/2^n)^(1/4:ℝ)) c g X :=
    ⟨(hw n).1,(hw n).2,fun x => (hg' x).trans
      (le_mul_of_one_le_right hframe.pos.le hpow),
      hK,hτ,⟨hpl,hpu.trans hp₂⟩,hm,by linarith only [hτ₁]⟩

  have hu' : TipAt S m K τ C α ((p/2^n)^(1/4:ℝ)) :=
    fun hL hr ha hw hx => hc hL ⟨rpow_pos_of_pos hpl _,hε'.1⟩ hr ha hw hx
  have he' := hq'.full hs he ht hf hd hD hu' hb
  rw [show w*2^(n+1)=2*(w*2^n) by ring,show L*2^(n+1)=2*(L*2^n) by ring]
  exact he'.trans (loss_le hK hτ' hC hD hα ⟨hpl,by linarith only [hpu,hp₂]⟩
    (by linarith only [hτ₁,hτ.2]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
