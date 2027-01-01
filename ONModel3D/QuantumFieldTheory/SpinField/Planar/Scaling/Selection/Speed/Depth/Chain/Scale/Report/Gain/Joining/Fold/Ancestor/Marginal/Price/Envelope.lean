module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Weight
import Mathlib.Tactic.Positivity

/-! Polynomial control in the box radius and the layer amplitude. All exponents are selected before the growth rate of a trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {m k N a b : ℕ} {D L c ε : ℝ}

def size (N : ℕ) (D : ℝ) := (1+(N:ℝ))*D

theorem size_le (N : ℕ) (hD : 1 ≤ D) : 1 ≤ size N D :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD

def Growth (f : ℕ → ℝ → ℝ) :=
  ∃ a : ℕ, ∃ C > (0:ℝ), ∀ N D, 1 ≤ D → 0 ≤ f N D ∧ f N D ≤ C * size N D^a

namespace Growth

variable {f g : ℕ → ℝ → ℝ}

theorem constant (h : 0 ≤ L) : Growth (fun _ _ => L) :=
  ⟨0,L+1,by positivity,fun _ _ _ => ⟨h,by rw [pow_zero,mul_one];exact le_add_of_nonneg_right zero_le_one⟩⟩

theorem volume : Growth (fun N _ => (N:ℝ)) := by
  refine ⟨1,1,one_pos,fun N D hD => ⟨Nat.cast_nonneg _,?_⟩⟩
  rw [one_mul,pow_one]
  exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) hD)

theorem amplitude : Growth (fun _ D => D) := by
  refine ⟨1,1,one_pos,fun N D hD => ⟨zero_le_one.trans hD,?_⟩⟩
  rw [one_mul,pow_one]
  exact le_mul_of_one_le_left (zero_le_one.trans hD) (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun N D => f N D + g N D) := by
  obtain ⟨a,A,hA,ha⟩ := hf
  obtain ⟨b,B,hB,hb⟩ := hg
  refine ⟨max a b,A+B,by positivity,fun N D hd => ?_⟩
  obtain ⟨hf,hf'⟩ := ha N D hd
  obtain ⟨hg,hg'⟩ := hb N D hd
  refine ⟨add_nonneg hf hg,?_⟩
  rw [add_mul]
  exact add_le_add (hf'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (size_le N hd) (le_max_left ..)) hA.le))
    (hg'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_le N hd) (le_max_right ..)) hB.le))

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun N D => f N D * g N D) := by
  obtain ⟨a,A,hA,ha⟩ := hf
  obtain ⟨b,B,hB,hb⟩ := hg
  refine ⟨a+b,A*B,by positivity,fun N D hd => ?_⟩
  obtain ⟨hf,hf'⟩ := ha N D hd
  obtain ⟨hg,hg'⟩ := hb N D hd
  refine ⟨mul_nonneg hf hg,(mul_le_mul hf' hg' hg (hf.trans hf')).trans_eq ?_⟩
  rw [pow_add,mul_mul_mul_comm]

theorem pow (hf : Growth f) (n : ℕ) : Growth (fun N D => f N D^n) := by
  obtain ⟨a,A,hA,ha⟩ := hf
  refine ⟨a*n,A^n,by positivity,fun N D hd => ?_⟩
  obtain ⟨hf,hf'⟩ := ha N D hd
  refine ⟨pow_nonneg hf _,(pow_le_pow_left₀ hf hf' _).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price
end
