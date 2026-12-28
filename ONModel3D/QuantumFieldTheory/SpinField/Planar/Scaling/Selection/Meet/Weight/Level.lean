module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Slice
import Mathlib.Tactic.Positivity

/-! Propagate the graphwise estimates from the first valid depth
to the common and actual depths in the weighted table space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω ι T R : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {X : Space Ω T R}
    {l : Filter ι} {a A : ι → ℝ} {n : ι → ℕ} {v : ι → T} {f : ι → ℕ → T}

/-- Finite-depth estimates in the current table weight. The refinement
threshold C may depend on this degree, but it precedes the choice of
the arbitrarily small growth exponent ε. -/
def Level (l : Filter ι) (X : Space Ω T R) (A : ι → ℝ) (n : ι → ℕ)
    (v : ι → T) (f : ι → ℕ → T) : Prop :=
  ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ δ > (0:ℝ),
    (∀ᶠ s in l, Slice X (f s) (v s) (n s) (A s) C c K) ∧
    ∀ ε > (0:ℝ), ∃ K₀ ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, X.size x ≤ A s →
      ∀ j ∈ Icc (start C (X.size x)) (n s),
        ‖X.read x (f s j)‖ ≤ K₀ * exp (ε * j - δ * X.size x)

/-- A strict reserve remains at the actual depth, even though the
individual finite-depth estimate admits subexponential growth in j. -/
theorem Level.decay (h : Level l X A n v f) (hr : Room l a A n) : Decay l X v := by
  obtain ⟨C,hC,c,hc,K,hK,δ,hd,hs,he⟩ := h
  obtain ⟨ε,hε,h₁⟩ := allowance hC hd
  obtain ⟨K₀,h₀,h₂⟩ := he ε hε
  refine ⟨min (δ/2) c, lt_min (by positivity) hc, allowanceCost K K₀ c δ,
    hK.trans (allowanceCost_ge hK h₀ hc), ?_⟩
  filter_upwards [hs, h₂, hr.depths C hC] with s hslice hstart hn
  exact hslice.bound hC hc hK h₀ hn h₁ fun x hx =>
    hstart x hx _ (mem_Icc.mpr ⟨le_rfl, (start_mono hC hx).trans hn⟩)

/-- Evaluate the finite-depth quantity at the common depth and cut
the resulting table to the graphs in the logarithmic window. -/
def common (X : Space Ω T R) (a : ι → ℝ) (f : ι → ℕ → T) (B D : ℕ) (s : ι) :=
  X.cut a B s (f s (depth a D s))

theorem Level.adjacent (h : Level l X A n v f) (hr : Room l a A n)
    (ha : PositiveScale l a) (B : ℕ) :
    Adjacent l a (common X a f B) (fun s => X.cut a B s (v s)) := by
  obtain ⟨C,hC,c,hc,K,hK,δ,_,hs,_⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [valid hC ha B] with D hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hs, hr.graphs B, hr.interior D, hD] with s hslice hA hn hJ
  exact hslice.cut hK hA hJ hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
