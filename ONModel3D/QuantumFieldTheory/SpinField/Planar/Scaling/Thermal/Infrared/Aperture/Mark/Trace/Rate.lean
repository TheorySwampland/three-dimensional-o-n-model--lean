module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Sum.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Funding
import Mathlib.Tactic.Positivity

/-! Choose the tube exponent before fixing the moment. The near and
far layers then have the same geometric decay at every temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Long.Cone.Calm (quota_spec quota_power exists_tuned)
open Current.Twist.Row.Aperture.Chosen (extent extent_pos)

theorem rates (hb : Bounds) (V : Annulus) : Rates V := by
  obtain ⟨d,hd,hguard⟩ := shell_rate
  obtain ⟨γ,C,hγ,hγ',hC,hvolume⟩ := thin hb V d
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned (by norm_num : (0:ℝ) < 1/2) hγ hγ'
  obtain ⟨B,hB,hfund⟩ := funds hb m
  obtain ⟨a,K₁,hK₁,hpay⟩ := hguard hb.hD hB ht.odd
  obtain ⟨b,K₂,hK₂,hbase⟩ := bottom hb.hD hB ht.odd
  let E₁ : ℝ := 2 + 3*2^m + 2^(1/2:ℝ)
  let E₂ : ℝ := 2 + 2*2^m*(hb.D/Power.floor) + 2^(1/2:ℝ)
  have hD := zero_lt_one.trans_le hb.hD
  have hf := Power.floor_pos
  have hE₁ : 0 < E₁ := by unfold E₁; positivity
  have hE₂ : 0 < E₂ := by unfold E₂; positivity
  have hv := extent_pos V
  refine ⟨d,d+5+T*(a+b),κ,K₁*E₁+K₂*E₂+(B+extent V*C),ht.kappa,by positivity,?_⟩
  intro τ v hu hmass
  have hr := hb.record τ v hmass
  filter_upwards [hvolume τ v hmass,eventually_ge_atTop (2^v)] with N hthin hN
  have h := hfund τ v N (by omega) hN hmass
  constructor
  · obtain ⟨hdv,-,hs,hs'⟩ := separation ht.two hu
    obtain ⟨-,hx,-⟩ := quota_spec (quota_power hγ' (le_refl v))
    have hl := hbase τ (n := limit v v γ) h hr hs hs' V (d+1)
      (ε := ((2:ℝ)^v)^(-α)) (c := ((2:ℝ)^v)^(γ/4)) (by positivity) (by positivity)
    have hrate := ht.bed_le hγ (inverse τ hr) (by positivity) (by positivity) hx
    exact combine τ h hthin ht hγ' hC hK₂ hE₂
      (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)
      (j := 0) (zero_add v) hdv (fun r x hx => by rw [zero_add]; exact hx.1) hrate hl
  · intro j t hj hu'
    obtain ⟨hdt,hs,-,hs'⟩ := separation ht.two hu'
    obtain ⟨hn,hx,-⟩ := quota_spec (quota_power hγ' (show t ≤ v by omega))
    have hl := hpay τ h hr hj hdt hs hs' hn hN V
      (ε := ((2:ℝ)^t)^(-α)) (c := ((2:ℝ)^t)^(γ/4)) (by positivity) (by positivity)
    have hrate := ht.rate_le hγ (by positivity) hx
    exact combine τ h hthin ht hγ' hC hK₁ hE₁
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
      hj hdt (fun _ _ hx => hx.1.1) hrate hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
