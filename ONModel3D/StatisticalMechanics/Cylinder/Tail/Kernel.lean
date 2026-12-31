module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Reading
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Mean

/-! A single posterior kernel on the physical torus. Its polynomial
decay is measured in the minimum-image distance, with the origin
assigned weight one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory Filter
open High (Torus)
open Stiffness.Mark (along vectors)
open Direction (north)
open Displacement (covariance separation)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N a b d : ℕ+} {β h : ℝ}

def kernel (β h : ℝ) (p : Site →+ T) (v : Spin N) (x y : T) :=
  ∫ σ, covariance (High.J β p) (along v.val (fun _ => h • (north N).val))
    (fun i => |along v.val (vectors σ) i|) x y ∂Ghost.law N β p h

def weight (z : Torus a b d) := max (1:ℝ) (separation z : ℝ)

def Decay (N a b d : ℕ+) (β h : ℝ) (q : ℕ) (K : ℝ) : Prop :=
  ∀ v : Spin N, (1:ℝ)/2 ≤ ⟪v.val, (north N).val⟫_ℝ →
  ∀ x y : Torus a b d, weight (y-x) ^ q * kernel β h (High.box a b d) v x y ≤ K

def Envelope (N : ℕ+) (β : ℝ) (P q : ℕ) : Prop :=
  ∃ C K h₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < h₀ ∧
    ∀ᶠ L : ℕ+ in atTop, ∀ a b d : ℕ+, Selected.Size P L a b d →
      ∀ h : ℝ, 0 ≤ h → h ≤ h₀ → C * Real.log L.val ≤ h * Fintype.card (Torus a b d) →
        Decay N a b d β h q K

theorem weight_ge (z : Torus a b d) : 1 ≤ weight z := le_max_left ..

theorem kernel_nonneg (β h : ℝ) (p : Site →+ T) (v : Spin N) (x y : T) :
    0 ≤ kernel β h p v x y := integral_nonneg fun _ => abs_nonneg _

theorem kernel_bound (hβ : 0 ≤ β) (hh : 0 ≤ h) (p : Site →+ T) (v : Spin N)
    (hv : (1:ℝ)/2 ≤ ⟪v.val, (north N).val⟫_ℝ) (x y : T) : kernel β h p v x y ≤ 2 := by
  have hg : ∀ i : T, 0 ≤ along v.val (fun _ => h • (north N).val) i := by
    intro i
    rw [along, real_inner_smul_right]
    exact mul_nonneg hh ((by norm_num : (0:ℝ) ≤ 1/2).trans hv)
  unfold kernel
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const (2:ℝ)) (ae_of_all _ fun σ => ?_)).trans_eq ?_
  · exact (Posterior.covariance hβ (fun i => abs_nonneg (along v.val (vectors σ) i)) hg p x y).trans_le
      (Posterior.cov_le_two ..)
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
end
