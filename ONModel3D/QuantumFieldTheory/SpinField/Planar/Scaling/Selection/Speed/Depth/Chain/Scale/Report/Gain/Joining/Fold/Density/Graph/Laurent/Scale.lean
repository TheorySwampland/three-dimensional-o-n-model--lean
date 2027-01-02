module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Peak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An arbitrarily bad estimate gives an almost homogeneous solution with a visible central coefficient. No inverse or dimension condition on the target is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent

open Filter
open Exterior (Rated weight weight_pos)
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}
    {γ ρ R B C : ℝ} {Y : ℤ → E} {Z : ℤ → V}

def Solves (σ : ι → ℤ) (A : ι → E →L[ℝ] V) (Y : ℤ → E) (Z : ℤ → V) : Prop :=
  ∀ n, HasSum (fun i => A i (Y (n+σ i))) (Z n)

def applyLine (σ : ι → ℤ) (A : ι → E →L[ℝ] V) (Y : ℤ → E) (n : ℤ) :=
  ∑' i, A i (Y (n+σ i))

theorem Solves.move (h : Solves σ A Y Z) (γ r : ℝ) (t : ℤ) :
    applyLine σ A (Laurent.move γ r t Y) = Laurent.move γ r t Z := by
  funext n
  apply HasSum.tsum_eq
  refine ((h (t+n)).const_smul (weight γ t/r)).congr_fun fun i => ?_
  rw [Laurent.move,map_smul,add_assoc]

def Bound (σ : ι → ℤ) (A : ι → E →L[ℝ] V) (γ C : ℝ) : Prop :=
  ∀ {Y : ℤ → E} {Z : ℤ → V} {U B : ℝ},
    Rated γ Y U → Rated γ Z B → Solves σ A Y Z → Rated γ Y (C*B)

theorem rescale (hc : 0 < C) (hγ : 0 < γ) (hl : γ ≤ 1) (h : ¬ Bound σ A γ C) :
    ∃ Y : ℤ → E, Rated γ Y 1 ∧ 1/2 ≤ ‖Y 0‖ ∧ Rated γ (applyLine σ A Y) (1/C) := by
  unfold Bound at h
  push Not at h
  obtain ⟨Y,Z,U,B,hy,hz,hs,hn⟩ := h
  have hB : 0 ≤ B :=
    (mul_nonneg (weight_pos hγ 0).le (norm_nonneg _)).trans (hz 0)
  obtain ⟨r,hr,h₀,t,ht⟩ := peak hy hn (mul_nonneg hc.le hB)
  have hr' := (mul_nonneg hc.le hB).trans_lt hr
  refine ⟨move γ r t Y,?_,?_,?_⟩
  · simpa only [div_self hr'.ne'] using move_bound hγ hl hr' t h₀
  · rw [move_norm hγ hr',add_zero,le_div_iff₀ hr']
    linarith only [ht]
  rw [hs.move]
  have he : B/r ≤ 1/C := (div_le_div_iff₀ hr' hc).mpr
    (by rw [one_mul,mul_comm]; exact hr.le)
  exact fun n => (move_bound hγ hl hr' t hz n).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent
end
