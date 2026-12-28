module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Dilation

/-!
# Weak Ward readings give actual insertion identities

The extracted coefficient is tested against every vector with the
radial positive form. The dilation and rotation equations may have
errors tending to zero. No differentiability of the limiting vector
is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ : ℝ} {m j : ℕ} {w : W} {v : V}

variable {C : W →ₗ[ℝ] V} {F : W → V → ℝ → ℝ} {f : Space → ℝ}

/-- F is the reading with the power of r already included. -/
structure Weak (A : Grading.Action W) (R : Grading.Action V) (B : Form V)
    (w : W) (d δ : ℝ) (j : ℕ) (C : W →ₗ[ℝ] V) (F : W → V → ℝ → ℝ) : Prop where
  limit : ∀ z y, Tendsto (F z y) (𝓝[>] 0) (𝓝 (B (C z) y))
  dilation : ∀ y, ∃ u : ℝ → ℝ,
    (∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (F w y) (u r) r) ∧
    Tendsto (fun r => r*u r + (d+δ-j)*F w y r - F w (R.D y) r) (𝓝[>] 0) (𝓝 0)
  rotation : j = 1 → ∀ i z y, Tendsto
    (fun r => F (A.T i z) y r + F z (R.T i y) r) (𝓝[>] 0) (𝓝 0)

theorem eq_of_pair (hb : Positive B) {x y : V} (he : ∀ z, B x z = B y z) : x = y := by
  apply sub_eq_zero.mp
  apply hb.zero
  rw [map_sub B,LinearMap.sub_apply,he,sub_self]

theorem Weak.eigen (hw : Weak A R B w d δ j C F) (hb : R.Radial B) (h : R.Law) :
    R.D (C w) = (d+δ-j) • C w := by
  refine eq_of_pair hb.toPositive fun y => ?_
  obtain ⟨u,hu,hl⟩ := hw.dilation y
  have ht := (hl.add (hw.limit w (R.D y))).sub ((hw.limit w y).const_mul (d+δ-j))
  have hv : Tendsto (fun r => r*u r) (𝓝[>] 0)
      (𝓝 (B (C w) (R.D y) - (d+δ-j)*B (C w) y)) := by
    simpa only [sub_add_cancel,add_sub_cancel_right,zero_add] using ht
  rw [hb.symmetric h,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mp (radial_zero hu (hw.limit w y) hv)

theorem Weak.turn (hw : Weak A R B w d δ j C F) (hb : R.Radial B) (h : R.Law)
    (hj : j = 1) (i : Fin 3) (z : W) : C (A.T i z) = R.T i (C z) := by
  refine eq_of_pair hb.toPositive fun y => ?_
  have hl := tendsto_nhds_unique ((hw.limit (A.T i z) y).add (hw.limit z (R.T i y)))
    (hw.rotation hj i z y)
  rw [hb.skew h]
  exact eq_neg_of_add_eq_zero_left hl

/-- Weak output of the charge experiment for a leading angular mode. -/
def Tests (A : Grading.Action W) (R : Grading.Action V) (B : Form V) (w : W)
    (d δ : ℝ) (f : Space → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a, Reading f j a →
    (j = 1 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → a u = a v) →
    ∀ y, ‖y‖ = 1 → ∃ (C : W →ₗ[ℝ] V) (L : V →ₗ[ℝ] ℝ) (F : W → V → ℝ → ℝ),
      Weak A R B w d δ j C F ∧ a y = L (C w)

theorem Tests.capture (ht : Tests A R B w d δ f) (hb : R.Radial B) (h : R.Law) :
    Captured A R w d δ f := by
  intro j hj hu a ha hh y hy
  obtain ⟨C,L,F,hw,hl⟩ := ht j hj hu a ha hh y hy
  exact ⟨C,L,hw.eigen hb h,hw.turn hb h,hl⟩

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
