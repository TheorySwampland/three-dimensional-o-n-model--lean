module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Frame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A single analytic table in the reserve norm supplies every weaker
row of the comparison with a common radius and bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V H σ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {l : Filter σ} {α : ι →₀ ℕ} {h : (ι → ℝ) → H} {r s K L : ℝ}

omit [DecidableEq ι] in
theorem Principal.weaken (hh : Principal h α s L) (hr : 0 < r) (hs : r ≤ s)
    (hk : L ≤ K) : Principal h α r K := by
  refine ⟨hh.active, hr, hh.constant.trans hk, fun y hy => ?_⟩
  obtain ⟨b, he, hu, hl⟩ := hh.unit y (hy.trans hs)
  exact ⟨b, he, hu.trans hk, hl.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

def reserve (P : V →L[ℝ] E) (J : X →L[ℝ] E) (R : ∀ η, V →L[ℝ] T η)
    (Z : (ι → ℝ) → V) (f : (ι → ℝ) → X)
    (W : (ι → ℝ) → E →L[ℝ] V) (D : (ι → ℝ) → E →L[ℝ] E) : Frame ι X E T where
  φ y := P (Z y - Z 0)
  J := J
  f := f
  Z η := R η ∘ Z
  W η y := (R η).comp (W y)
  D := D

variable {P : V →L[ℝ] E} {J : X →L[ℝ] E} {R : ∀ η, V →L[ℝ] T η}
    {Z : (ι → ℝ) → V} {f : (ι → ℝ) → X}
    {W : (ι → ℝ) → E →L[ℝ] V} {D : (ι → ℝ) → E →L[ℝ] E}

/-- Only the readout P must survive restriction. No inverse to R or
uniform bound on an inverse is used. -/
def Restricts (P : V →L[ℝ] E) (R : ∀ η, V →L[ℝ] T η) : Prop :=
  ∀ η ∈ Ioc (0 : ℝ) 1, ‖R η‖ ≤ 1 ∧ ∃ Q : T η →L[ℝ] E, Q.comp (R η) = P

theorem regular_of_reserve {φ : (ι → ℝ) → E} {Y : ι → (ι →₀ ℕ) → V}
    {g : ι → (ι →₀ ℕ) → E} (he : φ = fun z => P (Z z - Z 0))
    (hh : Principal h α r K) (hr : Restricts P R)
    (hc : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ 1 φ z ∧ ‖fderiv ℝ φ z‖ ≤ K ∧
      ‖f z‖ ≤ K * ‖h z‖ ∧ ContDiffAt ℝ 1 (J ∘ f) z ∧ ContinuousAt D z ∧
      ContDiffAt ℝ 1 Z z ∧ ContinuousAt W z ∧ ‖Z z‖ ≤ K)
    (hY : Convergent (form φ Z W) Y r) (hg : Convergent (form φ (J ∘ f) D) g r)
    (hy : factor Y r α 0 ≤ K) (hb : factor g r α 1 ≤ K)
    (ht : Reads l P J α Y g) : Regular l (reserve P J R Z f W D) h α r K := by
  subst φ
  have hz (z) (h : ‖z‖ ≤ r) := (hc z h).2.2.2.2.2
  refine ⟨hh, fun z h => (hc z h).1, fun z h => (hc z h).2.1, fun z h => (hc z h).2.2.1,
    fun z h => (hc z h).2.2.2.1, fun z h => (hc z h).2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro η _ z h
    exact (R η).contDiff.contDiffAt.comp z (hz z h).1
  · intro η _ z h
    exact continuousAt_const.clm_comp (hz z h).2.1
  · intro η hη z h
    exact ((R η).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hr η hη).1).trans (hz z h).2.2)
  intro η hη
  obtain ⟨Q, Y', hs, hu, ht'⟩ := restrict_row hY ht (hr η hη).1
    (fun z h => (hz z h).1.differentiableAt_one) (hr η hη).2
  exact ⟨Q, Y', g, hs, hg, hu.trans hy, hb, ht'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
