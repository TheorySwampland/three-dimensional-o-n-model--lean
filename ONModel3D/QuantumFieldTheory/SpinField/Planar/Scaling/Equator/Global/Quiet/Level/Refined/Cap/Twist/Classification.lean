module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fee
import Mathlib.Tactic.Positivity

/-! On the two hyperboloids keep the rapidities instead of assuming
modular invariance. The tree estimate forces invariance on the primary
and kills its coefficient whenever the normalized level factor is
strictly below one. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Set Filter
open scoped Topology

variable {a g : ℝ → ℂ} {p d : ℝ}

def Windows (a : ℝ → ℂ) (d p : ℝ) : Prop :=
  ∃ (k : ℕ) (N : ℝ → ℕ), Tendsto N atTop atTop ∧
    ∃ q ∈ Ico (0:ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ s : ℝ, R ≤ |s| → ∃ T : Tree k (N s) (change a d s), T.Bound C p q

theorem classify (h : RealRow g a) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1)
    (hw : Windows a d p) :
    (∀ t, g t = a 0) ∧ (p < 1 → ∀ t, g t = 0) := by
  obtain ⟨k,N,hN,q,hq,C,hC,R,hR,he⟩ := hw
  have hl (s : ℝ) (hs : R ≤ |s|) : ‖change a d s‖ ≤ (k:ℝ)*C*fee p q (N s) := by
    obtain ⟨T,hT⟩ := he s hs
    exact T.estimate hT
  have hn : 0 ≤ (k:ℝ)*C := by positivity
  have hv := h.fixed hd hR (fun s hs => (hl s hs).trans
    (mul_le_mul_of_nonneg_left (fee_bound hp hq _) hn))
  refine ⟨fun t => (hv t).1,fun ht t => ?_⟩
  have hm := ((fee_limit ⟨hp.1,ht⟩ hq).comp hN).const_mul ((k:ℝ)*C)
  rw [mul_zero] at hm
  have hx : Tendsto (change a d) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop R).mono
      fun s hs => hl s (hs.trans (le_abs_self _))) hm
  exact (hv t).1.trans (vanishes hd (fun u => (hv u).2) hx 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
