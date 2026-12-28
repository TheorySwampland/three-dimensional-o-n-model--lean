module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Restore
import Mathlib.Tactic.Linarith

/-! Varying terminal experiments with the geometry of a fixed graph
cutoff and the ordinary moments as the stationary targets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory WordJet
open scoped Classical

/-- The actual finite terminal experiment at depth J. The raw sphere
projections and their joint annulus transport are in one law. The
alphabet, relative radii, center motions, leading amplitude and
dimension may vary from one experiment to the next. -/
def Experiment (t : Table) (z : ℝ) (J : ℕ) (W b ℓ₀ σ θ K L B : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
    (_ : Fintype t.I) (x : Ω → t.Ω) (Y O : t.I → MeasurableSpace Ω)
    (f q : t.I → Ω → ℝ) (u R : t.I → ℝ) (δ ℓ Δ : ℝ),
    ℓ₀ ≤ ℓ ∧ Record μ t x ∧ Observed μ t x Y f u ∧
    Ring μ Y O f 1 δ ∧ δ ≤ exp (-2*θ*(J:ℝ)^3) ∧
    (∀ i, exp (-W) ≤ R i ∧ R i ≤ exp W) ∧
    (∀ i, Leg μ (f i) (q i) (u i) ((b^J)⁻¹ / R i) ℓ Δ σ K L) ∧
    Mixed μ t.legs (fun i => (b^J)⁻¹ / R i) Δ f q B ∧
    z = ∫ w, word t.legs q w ∂μ

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {b C ℓ₀ σ θ K L B d : ℝ} {t : ℕ → ι → Table} {z : ι → ℝ}

theorem restored (ha : PositiveScale l a) (hb : 1 < b) (hs : 0 < σ) (hl : 0 < ℓ₀)
    (hk : 0 ≤ K) (hL : 0 ≤ L) (hθ : 0 < θ) (hd : 1 ≤ 2*d) (hℓ : 1 ≤ ℓ₀*d)
    (hB : 1 ≤ B) (hn : ∀ᶠ D in atTop, ∀ᶠ s in l, ((t D s).legs.card : ℝ) ≤ C * window a s)
    (he : ∀ᶠ D in atTop, ∀ᶠ s in l,
      Experiment (t D s) (z s) (depth a D s) (C * window a s) b ℓ₀ σ θ K L B) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, Restored (t D s) (z s) (depth a D s) (2*d*B)
      (legCost K L) (2*log b/3 * σ) := by
  filter_upwards [prepare ha hb C hs hl hk hL hθ, hn, he] with D hu hv hm
  filter_upwards [hu,hv,hm] with s hr hc hx
  obtain ⟨Ω,mΩ,μ,hμ,I,x,Y,O,f,q,u,R,δ,ℓ,Δ,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hx
  have h₉ := hℓ.trans (mul_le_mul_of_nonneg_right h₀ (show 0 ≤ d by linarith only [hd]))
  rw [h₈]
  refine restore hr.1 h₀ hd h₉ hB (hr.2.1 _ hc) h₁ h₂ h₃ h₄ ?_ h₆ h₇
  intro i
  exact hr.2.2 (R i) (by rw [neg_mul]; exact (h₅ i).1) (h₅ i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
