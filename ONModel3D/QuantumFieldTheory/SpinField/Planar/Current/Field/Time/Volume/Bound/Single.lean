module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Light
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Reject

/-! A single set of exponents works at every auxiliary displacement,
for every entrance measure and all prefix dependent weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Long.Cone.Calm (exists_tuned)
open Rate (amount)


variable {ρ A F : ℝ} {N : ℕ}

theorem layers (hA : 1 ≤ A) (hF : 1 ≤ F) (hρ : 0 ≤ ρ) (hr : ρ < 3)
    (hN : 1 ≤ N) (hg : 3/(N:ℝ) < 3-ρ) :
    ∃ γ W κ C : ℝ, ∃ t₀ : ℕ, γ ≤ 1 ∧ 1 ≤ W ∧ 0 < κ ∧ 0 < C ∧
      ∀ k : ℕ, ∀ {S : Arrival}, Ready S ρ A F N k →
        Layer.Single model S k (unit (2^k)) γ κ W C t₀ ∧ Layer.Bad model S k γ W t₀ := by
  obtain ⟨γ,W,hγ,hγ',hW,hb⟩ := Layer.reject (ρ := ρ) hA
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned (sub_pos.mpr hg) hγ hγ'
  obtain ⟨C,hC,t₀,hc⟩ := Rate.light hA hF hρ hr hN hg hγ ht
  have hw := zero_le_one.trans hW
  have hf := zero_le_one.trans hF
  refine ⟨γ,W,κ,C + (W + F*A^2),t₀,hγ',hW,ht.kappa,by positivity,?_⟩
  intro k S h
  refine ⟨?_,hb N k S F h t₀⟩
  intro i t hit ht₀ Ω _ μ a p ha d hd hp hh
  have hn := (Rate.amount_pos k t γ).le
  refine h.excess hw ht.event ha hd hh (hc k h i t hit ht₀ ha _ ?_ ?_ ?_)
  · exact hd.mono fun _ hω => (quota_bounds hω hn).1
  · exact hd.mono fun _ hω => (quota_bounds hω hn).2
  exact hp.imp_right fun hp' => hp'.mono fun _ hω => hω.quota (amount k t γ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
