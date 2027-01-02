module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Identity

/-! Pass from single pinned probabilities to the fixed real cylinder test without moving its support with the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin

open MeasureTheory Filter Finset Reference
open Reflect.Readout (Reads)
open scoped Classical Topology
open Metric Real
open Reversal.Monomial (touch conditioned)
open Reversal.Normalize (total total_regular numerator)
open Translation.Attach (sheet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M V : Finset Site} (T : Tilt A) {f : Test A} {s K δ : ℝ}
    (G : ℂ → Finset Site → ℂ)
    (L : (↥M → A) → ℂ → Finset Site → ℂ)

set_option maxHeartbeats 700000

variable {T G L} {U : ℕ → Tilt A} {S : ℕ → ℂ → Finset Site → ℂ}
    {R : ℕ → ∀ V : Finset Site, (↥V → A) → ℂ → Finset Site → ℂ}
    {P : ℕ → Test A → ℂ → ℂ} {t : ℝ}
    (ψ : Test A → Finset Site)
    (hy : ∀ {V : Finset Site} {f : Test A}, Reads V f → Reads (ψ f) f)
    (hz : ∀ {V : Finset Site} {f : Test A}, Reads V f → ψ f ⊆ V)
    (hp : ∀ m f, P m f = estimate (U m) (S m) (R m (ψ f)) f)

local notation "error₀" => fun m M w => gap (U m) (S m) (R m M) w

include hy hp in
theorem on_axis (hs : ∀ M : Finset Site, ∀ᶠ m in atTop, M ⊆ (U m).zone)
    (hr : ∀ M : Finset Site, ∀ p : ↥M → A,
      Tendsto (fun m => (gap (U m) (S m) (R m M) p t).re) atTop (𝓝 0))
    (hf : Reads V f) :
    Tendsto (fun m => ((U m).mean ∅ f t).re - (P m f t).re) atTop (𝓝 0) := by
  let M := ψ f
  let g := fun m (p : ↥M → A) =>
    f (Translation.complete M p) * (gap (U m) (S m) (R m M) p t).re
  have hm (p : ↥M → A) : Tendsto (fun m => g m p) atTop (𝓝 0) := by
    simpa only [g,mul_zero] using (hr M p).const_mul (f (Translation.complete M p))
  have ht : Tendsto (fun m => ∑ p, g m p) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ fun p _ => hm p
  refine ht.congr' ?_
  filter_upwards [hs M] with m hm'
  have he := congrFun (identity (U m) (S m) (R m M) hm' (hy hf)) (t:ℂ)
  rw [hp,← Complex.sub_re]
  rw [Pi.sub_apply,Finset.sum_apply] at he
  rw [he,Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
