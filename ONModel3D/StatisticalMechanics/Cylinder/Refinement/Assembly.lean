module

public import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Window
public import ONModel3D.StatisticalMechanics.Cylinder.High.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Endpoint
import Mathlib.Tactic

/-! Fix a common field exponent below one sixteenth of the spectral
exponent. This gives the pressure window and the oriented two-layer
law for every arithmetic mean of two half periods. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter
open Excess (lower upper)

variable {N : ℕ+} {β ρ A δ a : ℝ}

theorem of_power_bounds (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (h : Stiffness.ResponseLaw N β ρ A)
    (hδ : 0 < δ) (ha : δ < a/16) (ha' : a ≤ 1/2)
    (hc : ∀ r : ℕ, ∀ [NeZero r], Radial.Control N β r)
    (hs : ∀ r : ℕ, ∀ [NeZero r],
      Shape.Power N β ρ (spontaneousMagnetization N β) r δ a ∧
      Shape.Connected N β ρ (spontaneousMagnetization N β) r δ)
    (ht : High.Tail N β ρ (spontaneousMagnetization N β) δ)
    (ho : ∀ r R M : ℕ, ∀ [NeZero M], 0 < r → r ≤ R → r + R = 2*M →
      Gauge.Tilted N β ρ (spontaneousMagnetization N β) A r R M (lower δ)) :
    IsBulkStiffness N β ρ ∧ HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) := by
  let m := spontaneousMagnetization N β
  have hρ := h.onset.mpr hm
  have hd : δ < 1/4 := by linarith only [ha,ha']
  have hd' : δ < 1 := hd.trans (by norm_num)
  have he (r : ℕ) [NeZero r] : Shape.Estimate N β ρ m r (lower δ) (upper δ) :=
    Shape.Estimate.of_power hN hρ hm hδ ha ha' (hs r).1 (hs r).2
  have data (r : ℕ) [NeZero r] : Shape.Data N β ρ m δ r := by
    refine ⟨he r,he 1,?_,High.shape hβ.le ht r zero_lt_two,?_,?_⟩
    · simpa only [one_mul] using High.shape hβ.le ht r (by norm_num : (0:ℝ) < 1)
    · simpa only [div_eq_mul_inv,one_mul,mul_comm] using
        High.excess hβ.le ht (by norm_num : (0:ℝ) < 1/4)
    · simpa only [div_eq_mul_inv,one_mul,mul_comm] using
        High.excess hβ.le ht (by norm_num : (0:ℝ) < 1/2)
  have hw (r : ℕ) [NeZero r] : Shape.Window N β ρ m r (lower δ) (upper δ) := by
    obtain ⟨hr,h₁⟩ := Radial.pair (hc r) (hc 1) hN hβ hρ hm hδ hd' (data r)
    exact (data r).window hδ hd' hr h₁
  exact window hN hβ hm h
    (fun r _ => ⟨δ,hδ,hd,hw r,(data r).quarter,(data r).half⟩)
    (fun r R M _ hr hrR hM => ⟨lower δ,.of_forall (Excess.lower_pos δ),
      (hw M).endpoint,ho r R M hr hrR hM⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
