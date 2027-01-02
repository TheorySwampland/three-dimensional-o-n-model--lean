module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Margin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Place the local test, the retained centers and every full posterior box on one finite panel throughout the chosen time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

open Recovery.Layer.Band.Tree (combine le_combine)

def peak (j : ℕ → ℕ) (b m d B s : ℕ) :=
  B*reach m (d*j s) (radius (scale j) (b+4) s) 0

theorem peak_bound (ha : PositiveScale l (scale j)) (b m d B : ℕ) :
    Bounded l (scale j) (fun s => (peak j b m d B s:ℝ)) := by
  simp only [peak,Nat.cast_mul]
  exact (constant ha (Nat.cast_nonneg B)).mul (bound ha (b+4) m d)

structure Span (m B P t v n e u r R S : ℕ) : Prop where
  positive : 1 ≤ B
  origin : v ≤ n
  covered : P*(1+v) ≤ n
  size : 4 ≤ n
  square : r ≤ n
  small : 2*(1+n) ≤ e
  distant : P*(1+n) ≤ e
  peak : B*reach m t e 0 ≤ u
  available : u ≤ S
  short : t ≤ n
  live : t < R

theorem span (h : Window l (scale j) R S) (b m d P : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    ∀ᶠ s in l, Span m B P (d*j s) (radius (scale j) b s) (radius (scale j) (b+2) s)
      (radius (scale j) (b+4) s) (peak j b m d B s) (j s^2) (R s) (S s) := by
  filter_upwards [starts h d,widen h.live b P,widen h.live (b+2) P,
    widen h.live (b+2) 2,depth h.live b d,square h.live b,
    fits h (peak_bound h.live b m d B),h.live.window_top.eventually_ge_atTop 4]
    with s hs h₁ h₂ h₃ ht hr hu h₄
  simp only [exact_window] at hs ht hr h₄
  have he : j s^2 ≤ radius (scale j) (b+2) s := by exact_mod_cast hr
  have hj : 4 ≤ j s := by exact_mod_cast h₄
  refine ⟨hB,h₁.1,h₁.2,?_,he,h₃.2,h₂.2,le_rfl,hu,?_,?_⟩
  · exact le_trans (by nlinarith only [hj]) he
  · exact_mod_cast ht
  exact_mod_cast hs

variable {B t v n e u r R₀ S₀ i : ℕ}

theorem Span.locate (h : Span m B P t v n e u r R₀ S₀) (i : ℕ) (hi : i ≤ t) :
    e ≤ reach m t e i ∧ B*reach m t e i ≤ u := by
  have hl := interval hi m e
  exact ⟨hl.1,(Nat.mul_le_mul_left B hl.2).trans h.peak⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
