module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Grid.Common
import Mathlib.Tactic.Positivity

/-! A common signed covariance estimate for the full collection
of bounded observations in two opposite half boxes. The strict
gain comes from repeated visits to the zero layer, and the true
record is held fixed through the finite-volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset Filter UniqueCFT.Entropy
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos axial boxDensity)
open Equator.Window Equator.Window.Ramp
open Equator.Window.Bridge (Layout panel panel_price panel_sq panel_nonneg miss)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {Λ J P Q U : Finset Site} {L R : Panel} {M d β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {f g : Ramp.Channel.Field → ℝ}

theorem scalar (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∀ β ∈ Set.Ioo (0:ℝ) 1, ∀ k : ℕ, ∃ H > (0:ℝ),
      ∀ᶠ X : ℝ in atTop, ∀ B : ℕ, 1000 ≤ B → ∀ᶠ s : ℕ in atTop,
        ∀ (p : Site) (h : ℕ), 1 ≤ h → ∀ᶠ m : ℕ in atTop,
          controls ν p h m B s
            (H*((B:ℝ)+1)^6*(1/X^k+X^4*((h:ℝ)/s)^((2+κ)*β))) := by
  obtain ⟨κ,hκ,hu⟩ := uniform hν
  refine ⟨κ,hκ,fun β hβ k => ?_⟩
  obtain ⟨K,hK,hp⟩ := passage hν hβ
  obtain ⟨E,hE,hf⟩ := hu β hβ K hK
  obtain ⟨C,D,hC,hD,hr⟩ := Selection.Relative.Return.Power.Grid.common_forecast hν (k*2)
  have hc := zero_lt_one.trans_le hC
  have hd := zero_lt_one.trans_le hD
  refine ⟨6*C+64*E*D^4,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with X hR hX
  intro B hB
  have hx := zero_lt_one.trans_le hX
  let d := 2*C*((B:ℝ)+1)^6/X^k
  have hd' : 0 < d := by unfold d; positivity
  have hM := one_le_mul_of_one_le_of_one_le hD hX
  have hacc := accuracy hC hx B k
  filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with s hs hs' p h hh
  filter_upwards [hf p (2*B) s h (by omega) hs' hh] with m hm
  intro P Q hP hQ h₁ h₂
  let J := record p h (box m)
  have hJ : ∀ z ∈ J, z 0 = 0 := fun _ hz => (mem_filter.mp hz).2.1
  obtain ⟨L,R,hL,hR',hl,hr',hlp,hrq,_,_,ha,hb⟩ := hs B hB P Q J hP hQ h₁ h₂ hJ
  have h₃ := (mul_le_mul_of_nonneg_left ha zero_le_two).trans_lt hacc
  have h₄ := (mul_le_mul_of_nonneg_left hb zero_le_two).trans_lt hacc
  have hw : 0 ≤ ((h:ℝ)/s)^((2+κ)*β) := Real.rpow_nonneg (by positivity) _
  have hz := hp (L := L) (R := R) hs' hJ h₁ h₂ hM ⟨Subset.refl _,hL.2⟩ ⟨Subset.refl _,hR'.2⟩
    hl hr' hlp hrq hd' h₃ h₄ (hm.mono fun Λ hΛ => hΛ L R hL.1 hR'.1 hl hr' _ hM)
  intro f g hf hg hf' hg' hF hG
  exact (hz f g hf hg hf' hg' hF hG).trans (combine hc hd hE hx hw B k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
