module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum of the averaged readings of a block of cells is, up to
moments of order one, a reading of the spins near the faces of the
block. The bound depends on the number of cells alone. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The far ends at distance s from the start box. -/
@[expose] def beyond (e : Fin 3 → Bool) (s : ℕ) (l r : Site) : Site :=
  fun j => if e j then r j + s else l j - s

/-- The reading of the whole block with cells of width 2m+1. -/
@[expose] def shell (m : ℕ) (a b : Site) (σ : Ω) : ℝ :=
  blend m fun e o => wedge e (node (2*m+1) o a) (node (2*m+1) o fun j => b j + 1)
    (beyond e (2*m+1) (node (2*m+1) o a) (node (2*m+1) o fun j => b j + 1)) σ

theorem shell_depends (m : ℕ) (a b : Site) : DependsOn (shell m a b)
    {x : Site | ∃ j, |x j - (2*m+1)*a j| ≤ 4*(2*m+1) ∨ |x j - (2*m+1)*(b j+1)| ≤ 4*(2*m+1)} := by
  intro σ τ h
  refine sum_congr rfl fun i _ => congrArg (_ * ·) (wedge_depends _ _ _ _ fun x hx => h x ?_)
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,?_⟩
  have hb := abs_le.mp (base_bound i j)
  simp only [node,beyond] at hj
  push_cast at hj
  rcases hj with hj | hj | hj
  · left
    rw [hj,abs_le]
    constructor <;> linarith only [hb.1,hb.2]
  · right
    rw [hj,abs_le]
    constructor <;> linarith only [hb.1,hb.2]
  · split_ifs at hj
    · right
      rw [hj,abs_le]
      constructor <;> linarith only [hb.1,hb.2]
    · left
      rw [hj,abs_le]
      constructor <;> linarith only [hb.1,hb.2]

variable {ν : ProbabilityMeasure Ω}

theorem tame_shell (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (a b : Site), 1 ≤ m → (∀ j, a j ≤ b j ∧ b j - a j + 2 ≤ K) →
      Tame ν.toMeasure C fun σ => ∑ u ∈ cells a b,
        reading m (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) - shell m a b σ := by
  obtain ⟨C,hC,hx⟩ := tame_block hν K
  refine ⟨C,hC,fun m a b hm hab => ?_⟩
  let s := 2*m+1
  have he (σ : Ω) : ∑ u ∈ cells a b, reading m (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) -
      shell m a b σ = blend m fun e o => ∑ u ∈ cells a b, corner s e (node s o u) σ -
        wedge e (node s o a) (node s o fun j => b j + 1)
          (beyond e s (node s o a) (node s o fun j => b j + 1)) σ := by
    simp only [reading_blend,blend,shell,mul_sub,sum_sub_distrib,mul_sum]
    refine congrArg (· - _) (sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_))
    rw [corner_shift]
    refine congrArg (_ * corner s i.1 · σ) (funext fun j => ?_)
    simp only [node,Pi.add_apply,Pi.zero_apply]
    ring
  simp only [he]
  refine tame_blend hC m (F := fun e o σ => ∑ u ∈ cells a b, corner s e (node s o u) σ -
    wedge e (node s o a) (node s o fun j => b j + 1)
      (beyond e s (node s o a) (node s o fun j => b j + 1)) σ) fun i => ?_
  refine hx i.1 s (K*s) (base i) a b _ (by omega) le_rfl (fun j => (hab j).1) fun j => ?_
  obtain ⟨h₁,h₂⟩ := hab j
  have hs : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have h₃ : (s:ℤ)*a j ≤ s*(b j+1) := mul_le_mul_of_nonneg_left (by omega) hs
  have h₄ : (s:ℤ)*(b j - a j + 2) ≤ s*K := mul_le_mul_of_nonneg_left h₂ hs
  refine ⟨?_,?_⟩
  · simp only [node]
    linarith only [h₃]
  · simp only [beyond,node]
    push_cast
    split_ifs
    · exact ⟨le_rfl,by linarith only [h₄]⟩
    · exact ⟨by linarith only [],by linarith only [h₄]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
