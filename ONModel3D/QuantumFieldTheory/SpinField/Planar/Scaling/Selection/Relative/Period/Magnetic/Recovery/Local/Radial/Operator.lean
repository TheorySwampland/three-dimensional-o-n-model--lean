module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Projection


/-! A normal mass implements both ends of the radial recurrence.
The full step is compared modulo the common zero observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]


structure Operator (ι X : Type) [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] where
  column : ι → X
  row : ι → X →L[ℝ] ℝ
  arm : ℕ → X →L[ℝ] X
  shrink : ℕ → X →L[ℝ] X
  free : Submodule ℝ X
  kill : ∀ i x, x ∈ free → row i x = 0
  decay : fast arm
  renewal : ∀ x n, shrink (n+1) x - (arm n x +
    ∑ k ∈ Finset.range n, ∑ i, row i (shrink (n-k) x) • arm k (column i)) ∈ free

namespace Operator

variable (R : Operator ι X)

def external : Submodule ℝ (X →L[ℝ] ℝ) :=
  ⨅ y : R.free, (ContinuousLinearMap.apply ℝ ℝ (y.val : X)).ker

theorem mem_external {L : X →L[ℝ] ℝ} : L ∈ R.external ↔ ∀ y ∈ R.free, L y = 0 := by
  simp only [external,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply,Subtype.forall]

theorem member (i : ι) : R.row i ∈ R.external :=
  (R.mem_external).mpr (R.kill i)

def entry (i j : ι) (n : ℕ) := R.row i (R.arm n (R.column j))

def path (x : X) (i : ι) (n : ℕ) := R.row i (R.shrink (n+1) x)

theorem read {L : X →L[ℝ] ℝ} (hL : L ∈ R.external) (x : X) (n : ℕ) :
    L (R.shrink (n+1) x) =
      L (R.arm n x) + ∑ i, delay (fun k => L (R.arm k (R.column i))) (R.path x i) n := by
  have ht := R.mem_external.mp hL _ (R.renewal x n)
  rw [map_sub,sub_eq_zero,map_add] at ht
  rw [ht,map_sum]
  refine congrArg (_ + ·) ?_
  unfold delay
  rw [sum_comm (s := Finset.univ)]
  refine sum_congr rfl fun k hk => ?_
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := mem_range.mp hk
  rw [map_smul,smul_eq_mul,path,show n-(k+1)+1 = n-k by omega,mul_comm]

theorem solves {L : X →L[ℝ] ℝ} (hL : L ∈ R.external) (x : X) :
    Radial.solves R.entry (fun i n => R.row i (R.arm n x))
      (fun j n => L (R.arm n (R.column j))) (fun n => L (R.arm n x))
      (fun n => L (R.shrink (n+1) x)) :=
  ⟨R.path x,fun i => R.read (R.member i) x,R.read hL x⟩

theorem arm_fast (x : X) : fast (fun n => R.arm n x) :=
  R.decay.map (ContinuousLinearMap.apply ℝ X x)

theorem entry_fast (i j : ι) : fast (R.entry i j) :=
  (R.arm_fast (R.column j)).map (R.row i)

end Operator

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
