module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Guide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Axis

/-! The real limit and the central Taylor comparison need only be checked on the individual words of the tested support. -/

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

include hy hz hp in
theorem consistent (hd : ∀ m, (U m).Disk δ K)
    (hv : ∀ᶠ m in atTop, ∀ n, 8*n ≤ m → window n ⊆ (U m).zone)
    (hg : ∀ᶠ m in atTop, Reversal.Local 0 (U m).zone (S m) ∧
      total (U m).zone (S m) 0 ≠ 0)
    (hr : ∀ M : Finset Site, ∀ w : ↥M → A,
      Tendsto (fun m => (gap (U m) (S m) (R m M) w t).re) atTop (𝓝 0))
    (hc : ∀ p k : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m → ∀ M ⊆ window n, M.card ≤ p → ∀ w,
        Reversal.Local 0 (U m).zone (R m M w) ∧
        ∀ i ≤ k, |jet (gap (U m) (S m) (R m M) w) i| ≤ C * exp (-c*m)) :
    Consistent P U t := by
  refine ⟨?_,?_⟩
  · intro V f hf
    refine on_axis ψ hy hp ?_ hr hf
    intro M
    obtain ⟨n,hn⟩ := (window_contains M).exists
    filter_upwards [hv,eventually_ge_atTop (8*n)] with m hm he
    exact hn.trans (hm n he)
  intro p k
  obtain ⟨C,c,hC,hc',he⟩ := hc p k
  refine ⟨(Fintype.card A:ℝ)^p*C,c,hc',?_⟩
  filter_upwards [hv,hg,he] with m hm hG hu n hn i hi f hf
  obtain ⟨V,hV,hv',hF⟩ := hf
  have hs := (hz hF).trans hV
  have hk := (card_le_card (hz hF)).trans (show V.card ≤ p by omega)
  have hh := hu n hn _ hs hk
  rw [hp,mul_assoc]
  exact bound (U m) (S m) (R m (ψ f)) (hs.trans (hm n hn)) (hy hF)
    (hd m) hG.1 hG.2 (fun w => (hh w).1) hk (mul_nonneg hC (exp_pos _).le)
    (fun w => (hh w).2 i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
