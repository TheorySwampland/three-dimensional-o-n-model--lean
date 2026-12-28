module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Wall

/-! Uniform dual estimate at a fixed distant point. The test selected
to witness a violation can depend on the lattice and on the width.
A Cauchy estimate for changes of width permits passing from that fixed
selection to the point limit before returning to the original width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
variable {y : ℝ}

def evaluate (V : ℝ → κ → ι → Wall.Observable) (d y : ℝ) (ε : κ) (j : ι) (F : Observable) :=
  y ^ (2 * d) * ∫ σ, F σ * V y ε j σ ∂vacuum

def Stable (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (d s y : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ ε in m, ∀ᶠ ε' in m, ∀ᶠ j in l,
    ∀ F : Observable, UnitWall ⌊s * N j⌋₊ F →
      |evaluate V d y ε j F - evaluate V d y ε' j F| ≤ δ

theorem UnitWall.zero (r : ℕ) : UnitWall r 0 := by
  refine ⟨.of_continuous continuous_const,fun _ _ _ => rfl,?_⟩
  simp

theorem Decay.uniform [m.NeBot] (h : Decay l m N V d C L) (hs : 0 < s) (hy : 0 < y)
    (hL : L * s < y) (hw : Stable l m N V d s y) {A : ℝ} (ha : C < A) :
    ∀ᶠ ε in m, ∀ᶠ j in l, ∀ F : Observable, UnitWall ⌊s * N j⌋₊ F →
      |evaluate V d y ε j F| ≤ A * s ^ d := by
  classical
  let δ := (A * s ^ d - C * s ^ d) / 2
  have hp : 0 < δ :=
    half_pos (sub_pos.mpr (mul_lt_mul_of_pos_right ha (Real.rpow_pos_of_pos hs _)))
  filter_upwards [hw δ hp] with ε hε
  let Bad (j : ι) (F : Observable) := UnitWall ⌊s * N j⌋₊ F ∧
    ¬ |evaluate V d y ε j F| ≤ A * s ^ d
  let X (j : ι) := if hj : ∃ F, Bad j F then hj.choose else 0
  have hx (j) : UnitWall ⌊s * N j⌋₊ (X j) := by
    unfold X
    split
    · rename_i hj
      exact hj.choose_spec.1
    · exact UnitWall.zero _
  obtain ⟨G,hg,hu⟩ := h.wall hs (.of_forall hx) hy hL
  have h₁ : ∀ᶠ ε' in m, ∀ᶠ j in l, |evaluate V d y ε' j (X j)| ≤ C * s ^ d + δ :=
    eventually_curry_iff.mp (hg.abs.eventually_le_const (hu.trans_lt (lt_add_of_pos_right _ hp)))
  obtain ⟨ε',h₂,h₃⟩ := (hε.and h₁).exists
  filter_upwards [h₂,h₃] with j hj hj'
  intro F hF
  by_contra hn
  have he : ∃ G, Bad j G := ⟨F,hF,hn⟩
  have hb : Bad j (X j) := by rw [show X j = he.choose from dite_eq_left he]; exact he.choose_spec
  apply hb.2
  have ht := (abs_sub_abs_le_abs_sub (evaluate V d y ε j (X j))
    (evaluate V d y ε' j (X j))).trans (hj _ (hx j))
  unfold δ at hj' ht
  linarith only [ht,hj']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
