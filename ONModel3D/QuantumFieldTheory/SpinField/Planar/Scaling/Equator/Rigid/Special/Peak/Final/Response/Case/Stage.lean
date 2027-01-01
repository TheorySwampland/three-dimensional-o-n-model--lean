module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Put the unscaled and working frames on one visit, with shared
normalization and the same physical test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}

open Moment.Offset (widen)

structure Stage (F : Frame) {T : Design F.ν G} {m : ℕ} {p C : ℝ} (X : Choice T m p C)
    (τ : Rates) (M B a q₀ H : ℝ) : Prop where
  test : 5 ≤ τ.b_f*M/100
  original : Visit F X (band τ M) (M/2) a q₀ (Moment.small τ M 1)
  unit : Visit (Unit.frame F B) X (Moment.shifted τ M B) (M/2)
    (Unit.total a B p) q₀ (Moment.small τ M B)
  widths : Widths (Moment.shifted τ M B) G T.Y.μ T.e (τ.b_f*M/100) (M/2)
  move : 1 ≤ B → Motion τ M B T.Y.σ m
  threshold : X.Z ≤ horizon τ M
  drift : DriftBound F a (M/2) H (slopeRate m) m
  scaled : DriftBound (Unit.frame F B) (Unit.total a B p) (M/2) H (slopeRate m) m
  price : 1 ≤ H

namespace Stage
variable (h : Stage F X τ M B a q₀ H)
include h

theorem regular (hb : 0 < B) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hg : Test B x g) (J : Site → ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (observe F (band τ M) q g J i) := by
  rcases le_total B 1 with h'|h'
  · have hw : Moment.shifted τ M B = Unit.window B (band τ M) := by
      rw [adjusted_window τ M hb,small_window τ M ⟨hb,h'⟩]
      rfl
    have he := h.unit.smooth le_rfl (units_smooth hq B) (hg.normalize hb) J i
    rw [hw] at he
    rw [unit_observe hb]
    exact contDiff_const.smul he
  exact h.original.smooth h' hq hg J i

theorem taller (hB : B ∈ Icc (1/2:ℝ) 10) (hℓ : 10^4 ≤ ℓ)
    (ht : ℓ^2 ≤ L) (hd : Range B 1 L c x (τ.b_f*M/100)) :
    1 ≤ ℓ/B ∧ ℓ/B ≤ (Moment.shifted τ M B).L ∧ ℓ ≤ (band τ M).L := by
  have hb := hd.positive
  have h₀ : 1 ≤ ℓ := by linarith only [hℓ]
  have hu := h.widths
  have he : ℓ ≤ (band τ M).L := by
    have hl : ℓ ≤ L := (le_self_pow₀ h₀ (by norm_num : (2:ℕ) ≠ 0)).trans ht
    refine hl.trans ((log_le_iff_le_exp (zero_lt_one.trans_le hd.size)).mp ?_)
    exact hd.wide.trans (by
      have hh := h.test
      have hs := hu.edge
      change exp (τ.b_f*M)/B ≤ exp (τ.b₄*M)/B at hs
      have ht' := exp_le_exp.mp ((div_le_div_iff_of_pos_right hb).mp hs)
      linarith only [ht',hh])
  exact ⟨(one_le_div hb).mpr (by linarith only [hB.2,hℓ]),
    div_le_div_of_nonneg_right he hb.le,he⟩

end Stage
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
