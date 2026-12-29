module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced

/-! Pass finite signed time filters from the periodic transfer to whole-plane matrix elements. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory StatisticalMechanics
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open Light.Plane (Whole step)
open Light.Edge (digit digit_dense)
open Light.Frequency (displacedSample)
open Light.Slab (Cancellation)
open Light.Slab.Cancellation (offsets mem_offsets)
open Light.Slab.Word (Period limits)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

@[expose] def trial {I : Type*} [Fintype I] [DecidableEq I] (K X Y : Matrix I I ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) : Matrix I I ℂ :=
  ∑ j ∈ offsets m, (p (Pi.single j 1)) •
    (if 0 ≤ j then K^(2*(L-j.natAbs))*X*K^(2*j.natAbs)*Y*K^(2*L)
      else K^(2*L)*Y*K^(2*j.natAbs)*X*K^(2*(L-j.natAbs)))

private def filtered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A X Y : E →L[ℂ] E) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) : E →L[ℂ] E :=
  ∑ j ∈ offsets m, (p (Pi.single j 1)) •
    (if 0 ≤ j then A^(L-j.natAbs)*X*A^j.natAbs*Y*A^L
      else A^L*Y*A^j.natAbs*X*A^(L-j.natAbs))

private theorem inner_filtered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A X Y : E →L[ℂ] E) (x y : E) {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}
    (hp : Cancellation m H p) (L : ℕ) :
    inner ℂ x (filtered A X Y p m L y) = p (displacedSample A X Y x y L) := by
  rw [hp.finite_sum]
  simp only [filtered, sum_apply, smul_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 0 ≤ j <;> simp only [displacedSample, hj, ite_true, ite_false]

private theorem testAt_trial (P : Period) {ν : ProbabilityMeasure Config}
    (hν : IsFreeBoundaryState betaChi ν) (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)
    {s t u w : Finset Bit} (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ) (hd : Disjoint u w)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) {m L : ℕ} (hL : 100*m < L) :
    Tendsto (fun v => P.testAt q (4*L) v (P.present v A) (P.present v B)
        (trial (P.K v) (P.present v X) (P.present v Y) p m L))
      limits (𝓝 (inner ℂ (digit hν s A ((Light.Plane.vacuum ν).val 0))
        (filtered (step hν) (digit hν u X) (digit hν w Y) p m L
          (digit hν t B ((Light.Plane.vacuum ν).val 0))))) := by
  have hv (x y : Whole ν) (c : ℂ) : inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c
  simp only [trial, filtered, map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply, inner_sum, hv]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hjL := (mem_offsets.mp hj).trans_lt hL
  by_cases hpos : 0 ≤ j
  · simp only [hpos, ite_true]
    exact (P.testAt_ordered hν q hq A X Y B hd (k := L-j.natAbs) (j := j.natAbs) (l := L)
      (by omega) (by omega) (show 2*(L-j.natAbs)+2*j.natAbs+2*L = 4*L by omega)).const_mul _
  · simp only [hpos, ite_false]
    exact (P.testAt_ordered hν q hq A Y X B hd.symm (k := L) (j := j.natAbs) (l := L-j.natAbs)
      (by omega) (by omega) (show 2*L+2*j.natAbs+2*(L-j.natAbs) = 4*L by omega)).const_mul _

theorem trial_bound (P : Period) {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {u w : Finset Bit} (X : Matrix (Row u) (Row u) ℂ) (Y : Matrix (Row w) (Row w) ℂ)
    (hd : Disjoint u w) {m H L : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}
    (hp : Cancellation m H p) (hL : 100*m < L) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ v in limits,
      ‖trial (P.K v) (P.present v X) (P.present v Y) p m L‖ ≤ ‖P.K v‖^(4*L)*δ) (x y : Whole ν) :
    ‖p (displacedSample (step hν) (digit hν u X) (digit hν w Y) x y L)‖ ≤ ‖x‖*(δ*‖y‖) := by
  let T := filtered (step hν) (digit hν u X) (digit hν w Y) p m L
  have hT : ‖T‖ ≤ δ := by
    refine P.bound_of_trials hν (4*L) (fun v => trial (P.K v) (P.present v X) (P.present v Y) p m L)
      T hδ h ?_ (fun q hq _ A => P.gram hν q hq A) (digit_dense hν)
    intro q hq s t A B
    exact testAt_trial P hν q hq A X Y B hd p hL
  rw [← inner_filtered (step hν) (digit hν u X) (digit hν w Y) x y hp L]
  exact (norm_inner_le_norm x (T y)).trans (mul_le_mul_of_nonneg_left
    ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg y))) (norm_nonneg x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
