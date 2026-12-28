module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Window
public import ONModel3D.StatisticalMechanics.Cylinder.High.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Endpoint
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Reduction
import Mathlib.Tactic

/-! Combine the spectral, radial and field estimates at the exact prism period used by the two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter
open Excess (lower upper)

variable {N : ℕ+} {β ρ m A δ : ℝ} {r : ℕ} [NeZero r]

/-- The upper-field estimate uses the short period L in all three doubling steps.
The same exponent is used at aspect ratios r and 1 within this one window. -/
structure Bounds (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop where
  positive : 0 < δ
  small : δ < 1 / 32
  tail : High.Tail N β ρ m δ
  peaks : Shape.Peaks N β ρ m r δ
  connected : Shape.Connected N β ρ m r δ
  cubePeaks : Shape.Peaks N β ρ m 1 δ
  cubeConnected : Shape.Connected N β ρ m 1 δ

theorem Bounds.data (b : Bounds N β ρ m r δ) (hN : 2 ≤ N.val) (hβ : 0 ≤ β)
    (hρ : 0 < ρ) (hm : 0 < m) : Shape.Data N β ρ m δ r := by
  refine ⟨Shape.Estimate.of_peaks hN hρ hm b.positive b.small b.peaks b.connected,
    Shape.Estimate.of_peaks hN hρ hm b.positive b.small b.cubePeaks b.cubeConnected,
    ?_, High.shape hβ b.tail r zero_lt_two, ?_, ?_⟩
  · simpa only [one_mul] using High.shape hβ b.tail r (by norm_num : (0:ℝ) < 1)
  · simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      High.excess hβ b.tail (by norm_num : (0:ℝ) < 1/4)
  · simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      High.excess hβ b.tail (by norm_num : (0:ℝ) < 1/2)

theorem Bounds.window (b : Bounds N β ρ (spontaneousMagnetization N β) r δ)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β)
    (hr : Radial.Control N β r) (hu : Radial.Control N β 1) :
    Shape.Window N β ρ (spontaneousMagnetization N β) r (lower δ) (upper δ) := by
  have hd : δ < 1 := b.small.trans (by norm_num)
  have D := b.data hN hβ.le hρ hm
  obtain ⟨hs,h₁⟩ := Radial.pair hr hu hN hβ hρ hm b.positive hd D
  exact D.window b.positive hd hs h₁

/-- Joint reduction at the arithmetic mean period. Each pair of half periods may use
its own field scale. Equal half periods suffice for the pressure estimate. -/
theorem of_bounds (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (h : Stiffness.ResponseLaw N β ρ A)
    (hc : ∀ M : ℕ, ∀ [NeZero M], Radial.Control N β M)
    (hf : ∀ r R M : ℕ, ∀ [NeZero M], 0 < r → r ≤ R → r + R = 2*M →
      ∃ δ, Bounds N β ρ (spontaneousMagnetization N β) M δ ∧
        Gauge.Tilted N β ρ (spontaneousMagnetization N β) A r R M (lower δ)) :
    IsBulkStiffness N β ρ ∧ HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) := by
  have hρ := h.onset.mpr hm
  refine window hN hβ hm h ?_ ?_
  · intro M _
    obtain ⟨δ,b,_⟩ := hf M M M (NeZero.pos M) le_rfl (two_mul M).symm
    have D := b.data hN hβ.le hρ hm
    exact ⟨δ,b.positive,b.small.trans (by norm_num),b.window hN hβ hρ hm (hc M) (hc 1),
      D.quarter,D.half⟩
  · intro r R M _ hr hrR hM
    obtain ⟨δ,b,ht⟩ := hf r R M hr hrR hM
    exact ⟨lower δ,.of_forall (Excess.lower_pos δ),
      (b.window hN hβ hρ hm (hc M) (hc 1)).endpoint,ht⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
