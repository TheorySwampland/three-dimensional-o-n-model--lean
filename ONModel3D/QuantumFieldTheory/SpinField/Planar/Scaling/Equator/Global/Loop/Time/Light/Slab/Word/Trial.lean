module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dense

/-! # Passing the signed transfer estimate to the whole plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


namespace Period

open Light.Plane (Whole step)
open scoped Matrix
open Frequency
open Edge (digit)
open Recovery.Plane.Sheet.Mirror.Time (Span)
open scoped Matrix.Norms.L2Operator

local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face
  (ProbabilityMeasure.toMeasure v)

variable (P : Period) {ν : ProbabilityMeasure Config}
  (hν : IsFreeBoundaryState betaChi ν) (q : ℕ → ℕ+)
  (hq : Tendsto (fun i => (q i).val) atTop atTop)
  {s t u w : Finset Bit}

def testAt (D : ℕ) (v : ℕ × ℕ) (U V : P.Op v) : P.Op v →ₗ[ℂ] ℂ where
  toFun M := P.finish q D v (Uᴴ * M * V)
  map_add' M N := by rw [mul_add,add_mul,map_add]
  map_smul' z M := by rw [mul_smul_comm,smul_mul_assoc,map_smul]; rfl

include hq in
theorem testAt_ordered (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ)
    (hd : Disjoint u w) {k j l D : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => P.testAt q D v (P.present v A) (P.present v B)
      (P.K v^(2*k) * P.present v X * P.K v^(2*j) * P.present v Y * P.K v^(2*l)))
      limits (𝓝 ⟪digit hν s A (Ω(ν)),(step hν^k * digit hν u X * step hν^j *
        digit hν w Y * step hν^l) (digit hν t B (Ω(ν)))⟫) := by
  have h := P.ordered hν q hq (star A) X Y B hd hk hl hD
  simp only [Edge.digit_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right] at h ⊢
  refine h.congr' ?_
  filter_upwards [P.present_star A] with v hv
  change P.present v (star A) = _ at hv
  rw [hv]
  change _ = P.finish q D v ((P.present v A)ᴴ * _ * P.present v B)
  simp only [mul_assoc]

include hq in
set_option maxHeartbeats 900000 in
theorem testAt_experiment (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ)
    (hd : Disjoint u w) (odd : Bool) (m L : ℕ) (hL : 100*m < L) :
    Tendsto (fun v => P.testAt q (4*L) v (P.present v A) (P.present v B)
      (Chess.experiment (P.K v) (P.present v X) (P.present v Y) odd m L))
      limits (𝓝 ⟪digit hν s A (Ω(ν)),displaced (step hν) (digit hν u X) (digit hν w Y)
        odd m L (digit hν t B (Ω(ν)))⟫) := by
  have hl := tendsto_finsetSum (Finset.range (100*m+1)) fun j hj =>
    (P.testAt_ordered hν q hq A X Y B hd (k := L-j) (j := j) (l := L) (D := 4*L)
      (by have := Finset.mem_range.mp hj; omega) (by omega)
      (by have := Finset.mem_range.mp hj; omega)).const_mul ((test odd m).coeff j)
  have hr := tendsto_finsetSum (Finset.range (100*m+1)) fun j hj =>
    (P.testAt_ordered hν q hq A Y X B hd.symm (k := L) (j := j) (l := L-j) (D := 4*L)
      (by omega) (by have := Finset.mem_range.mp hj; omega)
      (by have := Finset.mem_range.mp hj; omega)).const_mul (Frequency.phase odd * (test odd m).coeff j)
  have hv (x y : Whole ν) (c : ℂ) : ⟪x,c • y⟫ = c * ⟪x,y⟫ := inner_smul_right x y c
  simp only [Chess.experiment,map_sub,map_sum,map_smul,smul_eq_mul,← Nat.mul_sub,
    displaced_sum,sub_apply,inner_sub_right,sum_apply,inner_sum,smul_apply,hv]
  exact hl.sub hr

/-- A uniform estimate for the actual periodic transfer experiment gives
the corresponding estimate on the whole-plane operator. -/
theorem displaced_bound (X : Matrix (Row u) (Row u) ℂ) (Y : Matrix (Row w) (Row w) ℂ)
    (hd : Disjoint u w) (odd : Bool) (m L : ℕ) (hL : 100*m < L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ v in limits,
      ‖Chess.experiment (P.K v) (P.present v X) (P.present v Y) odd m L‖ ≤ ‖P.K v‖^(4*L)*δ) :
    ‖displaced (step hν) (digit hν u X) (digit hν w Y) odd m L‖ ≤ δ := by
  refine P.bound_of_trials hν (4*L)
    (fun v => Chess.experiment (P.K v) (P.present v X) (P.present v Y) odd m L) _ hδ h
    ?_ ?_ (Edge.digit_dense hν)
  · intro q' hq' s t A B
    exact P.testAt_experiment hν q' hq' A X Y B hd odd m L hL
  · exact fun q' hq' _ A => P.gram hν q' hq' A

end Period

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
