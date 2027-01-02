module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Available
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the already bounded stationary peak, without changing the relay, to control the physical change at every upper radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}
variable {ρ γ σ c q : ℝ} {p : Field κ}

theorem Available.visible (h : Available l T Y F K k a ρ γ σ ε)
    (hs : Holding l T Y F K k a) (ha : 0 < a)
    (hp : Rate ρ γ σ (span F) c q) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (he : a*((k:ℝ)+1) < ε) :
    ∀ᶠ z in late l T, ∀ i : ℕ, 4*i+1 ≤ z.2 →
      ∀ b x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |Y z.1 x y (z.2-1) i b k - Y z.1 x y z.2 i b k| ≤ exp (-discount c*z.2) := by
  obtain ⟨C,hC,h₀⟩ := hs
  filter_upwards [h,h₀,late_high.eventually (enlarge he (2*(C+1))),
    late_high.eventually (inside F K),late_high.eventually (available_range F K),
    late_high.eventually (receipt κ k q hp.positive)]
    with z ht hu hC₀ hh hv hr i hi b x hx y hy
  have hi' : 4*i ≤ z.2 := by omega
  obtain ⟨hi₀,hn⟩ := hh i hi'
  obtain ⟨n,hq⟩ := covered (by omega) hi₀
  exact (ht x hx y hy i (hv i hi') n hq).high hq hp (hn n hq) hε hc
    ha (hu x hx y hy) hC₀ hr hi b

theorem choose (k : ℕ) (hε : 0 < ε) : ∃ a > (0:ℝ), a*((k:ℝ)+1) < ε := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  exact ⟨ε/2 / ((k:ℝ)+1),by positivity,
    (div_mul_cancel₀ _ hk.ne').trans_lt (half_lt_self hε)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
