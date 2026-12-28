module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Drop
import Mathlib.Tactic.Ring

/-! The centered Taylor polynomial has degree m+1, no degree m
term, and a prepared lower part. Both substitutions factor out a
single power of the dominant coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {m : ℕ}

def gap (i : Fin m) : ℕ := m+1-i.val

theorem gap_pos (i : Fin m) : 0 < gap i := by unfold gap; omega

theorem total (i : Fin m) : i.val + gap i = m+1 := by unfold gap; omega

def read (b : Fin m → ℝ) (u s t : ℝ) : ℝ :=
  (∑ i, t^i.val * (s^gap i * b i)) + t^(m+1) * u

theorem read_inner (b : Fin m → ℝ) (u s t : ℝ) :
    read b u s (s*t) = s^(m+1) * ((∑ i, t^i.val * b i) + t^(m+1)*u) := by
  rw [read,mul_add,Finset.mul_sum,mul_pow,mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,← total i,pow_add]
  ring

theorem read_outer (b : Fin m → ℝ) (u s t : ℝ) :
    read b u (t*s) t = t^(m+1) * ((∑ i, s^gap i * b i) + u) := by
  rw [read,mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,← total i,pow_add]
  ring

structure Form (m : ℕ) (a : ι →₀ ℕ) (f : (ι → ℝ) × ℝ → ℝ) where
  b : Fin m → (ι → ℝ) → ℝ
  u : (ι → ℝ) × ℝ → ℝ
  lower : ∀ i, AnalyticAt ℝ (b i) 0
  unit : AnalyticAt ℝ u 0
  leading : u 0 ≠ 0
  selected : ∃ i, b i 0 ≠ 0
  center : mono a 0 = 0
  value : ∀ᶠ z in 𝓝 0, f z = read (fun i => b i z.1) (u z) (mono a z.1) z.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
