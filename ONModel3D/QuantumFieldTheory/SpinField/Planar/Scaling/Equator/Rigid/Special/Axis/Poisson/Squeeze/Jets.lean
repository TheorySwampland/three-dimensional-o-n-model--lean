module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


/-! Uniform weighted bounds and the pathwise chain rule for the real endpoint chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Squeeze


variable {q ε : ℝ} {g : ℝ → ℝ} {δ L : ℝ}

private theorem table (h : Box δ L (fun z => squeeze q z.1 g z.2)) (k N : ℕ) :
    ∃ C > (0:ℝ), ∀ i j : ℕ, i+j ≤ N → ∀ a, |a| ≤ δ/2 → ∀ s,
      ‖jet q g i j a s‖ ≤ C / (1 + Real.exp s)^k := by
  choose C hp hh using fun (i j : ℕ) => (h.rows i j).bound k
  let U := (Finset.range (N+1)) ×ˢ (Finset.range (N+1))
  refine ⟨1 + ∑ p ∈ U, C p.1 p.2,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun _ _ => (hp _ _).le)),fun i j hij a ha s => ?_⟩
  have he : jet q g i j a s = price (row (fun z => squeeze q z.1 g z.2) i j) (a,s) :=
    (h.entry (ha.trans_lt (half_lt_self h.width)) i j s).symm
  rw [he]
  refine (hh i j a ha s).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (Finset.single_le_sum (f := fun p : ℕ × ℕ => C p.1 p.2) (fun _ _ => (hp _ _).le)
    (show (i,j) ∈ U from Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)).trans
        (le_add_of_nonneg_left zero_le_one)

theorem jets (q : ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ i j : ℕ, i+j ≤ 2 → ∀ a, |a| < δ → ∀ s : ℝ,
      ContinuousAt (Function.uncurry (jet q g i j)) (a,s) ∧
      ‖jet q g i j a s‖ ≤ C / (1+Real.exp s)^k ∧
      ∀ {A S : ℝ → ℝ} {α σ t : ℝ}, A t = a → S t = s →
        HasDerivAt A α t → HasDerivAt S σ t →
        HasDerivAt (fun r => jet q g i j (A r) (S r))
          (α • jet q g (i+1) j a s + σ • jet q g i (j+1) a s) t := by
  obtain ⟨δ,L,h⟩ := calibration q hg hc
  obtain ⟨C,hC,hm⟩ := table h k 2
  have hd := h.width
  refine ⟨δ/2,half_pos hd,C,hC,fun i j hij a ha s => ?_⟩
  have hp := h.joint i j (ha.trans (half_lt_self hd)) s
  refine ⟨hp.tangent.continuousAt,hm i j hij a ha.le s,fun h₁ h₂ hu hv => ?_⟩
  exact hp.path (Prod.ext h₁ h₂) hu hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
