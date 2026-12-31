module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Flag

/-! Dilation covariance and convergence as the displacement
shrinks force triangularity. Equal-energy blocks are treated
at once, including all multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open Finset
open scoped Classical
variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι]
    (e : Module.Basis ι ℝ U) (d : ι → ℝ)

structure Diagonal (e : Module.Basis ι ℝ U) (d : ι → ℝ) (T : U →L[ℝ] U) : Prop where
  pos : ∀ i, 0 < d i
  read : ∀ x i, e.repr (T x) i = d i * e.repr x i

namespace Diagonal

variable {e d} {T : U →L[ℝ] U} (h : Diagonal e d T)
include h

omit [Fintype ι] in
theorem basis (j : ι) : T (e j) = d j • e j := by
  apply e.repr.injective
  ext i
  rw [map_smul,Finsupp.smul_apply,h.read,e.repr_self,Finsupp.single_apply]
  split
  · subst i
    rfl
  rw [mul_zero,smul_zero]

theorem flag_step (R : ℕ → U →L[ℝ] U)
    (hc : ∀ n x, R (n+1) (T x) = T (R n x))
    (hr : ∀ i j, Tendsto (fun n => e.repr (e j - R n (e j)) i) atTop (𝓝 0))
    {a : ℕ} {x : U} (hx : x ∈ flag e d a) : x - R 0 x ∈ flag e d (a+1) := by
  refine triangular e d _ (fun i j hij => ?_) hx
  let f := fun n => e.repr (e j - R n (e j)) i
  have he (n : ℕ) : d j * f (n+1) = d i * f n := by
    have hu : d j • (e j - R (n+1) (e j)) = T (e j - R n (e j)) := by
      rw [smul_sub,← map_smul (R (n+1)),← h.basis,hc,map_sub]
    have hs := congrArg (fun x => e.repr x i) hu
    change e.repr (_ • _) i = e.repr (T _) i at hs
    rw [map_smul,Finsupp.smul_apply,h.read] at hs
    exact hs
  have hle (n : ℕ) : |f 0| ≤ |f n| := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine ih.trans ((mul_le_mul_iff_right₀ (h.pos j)).mp ?_)
      have hu := congrArg abs (he n)
      rw [abs_mul,abs_mul,abs_of_pos (h.pos i),abs_of_pos (h.pos j)] at hu
      exact (mul_le_mul_of_nonneg_right hij (abs_nonneg _)).trans_eq hu.symm
  have ht := (hr i j).abs
  rw [abs_zero] at ht
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (.of_forall hle))

end Diagonal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
