module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Readout

/-! Row-dependent contractions read on the local physical space by a
single compression, with the full-plane action on represented vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole family physical placement embed)
open Light.Ultra (Space operator)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1)

def read : physical hν hv ht →L[ℂ] physical hν hv ht :=
  Light.Plane.read hν hv ht (Transfer.layer B hB)

theorem read_norm : ‖read hν hv ht hB‖ ≤ 1 := by
  let A := operator V (Transfer.layer B hB)
  let j := placement hν hv ht
  have hA : ‖A‖ ≤ 1 :=
    Light.Ultra.norm_operator V zero_le_one
      (Eventually.of_forall fun p => (Light.Plane.transfer_norm (B p.1) p).trans (hB p.1))
  change sInf {c : ℝ | 0 ≤ c ∧ ∀ x : physical hν hv ht, ‖read hν hv ht hB x‖ ≤ c * ‖x‖} ≤ 1
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨zero_le_one,fun x => ?_⟩
  rw [one_mul]
  let y := read hν hv ht hB x
  change ‖y‖ ≤ ‖x‖
  have he : ⟪y,y⟫_ℂ = ⟪j y,A (j x)⟫_ℂ :=
    Light.Plane.read_inner hν hv ht (Transfer.layer B hB) y x
  have hx : ‖A (j x)‖ ≤ ‖x‖ :=
    ((A.le_opNorm (j x)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans_eq (j.norm_map x)
  have hsq : ‖y‖^2 ≤ ‖y‖ * ‖x‖ := calc
    ‖y‖^2 = RCLike.re ⟪y,y⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    _ ≤ ‖⟪y,y⟫_ℂ‖ := RCLike.re_le_norm _
    _ = ‖⟪j y,A (j x)⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖j y‖ * ‖A (j x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * ‖x‖ := by rw [j.norm_map]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rcases (norm_nonneg y).eq_or_lt with hy|hy
  · rw [← hy]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using hsq) hy

theorem read_adjoint : ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := ↥(physical hν hv ht)) (F := ↥(physical hν hv ht)) (read hν hv ht hB) =
    read hν hv ht (B := fun n => (B n).adjoint)
      (fun n => (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n)) := by
  let C (n : ℕ) := (B n).adjoint
  have hC (n : ℕ) : ‖C n‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n)
  have he : operator V (Transfer.layer C hC) = star (operator V (Transfer.layer B hB)) :=
    Light.Ultra.operator_adjoint V (Eventually.of_forall fun p => (Transfer.transfer_adjoint (B p.1) p).symm)
  change ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := ↥(physical hν hv ht))
    (F := ↥(physical hν hv ht)) (read hν hv ht hB) = read hν hv ht hC
  simp only [read,← Light.Plane.pullback_read]
  rw [he,Light.Recover.pullback_star]
  rfl

theorem read_inner {x y : physical hν hv ht} {X Y : Space U (family ν)}
    (hx : placement hν hv ht x = embed hν hv X) (hy : placement hν hv ht y = embed hν hv Y) :
    ⟪x,read hν hv ht hB y⟫_ℂ = ⟪X,operator U (Transfer.whole B hB) Y⟫_ℂ := by
  rw [read,Light.Plane.read_inner,hx,hy,Transfer.intertwine hν hv hB Y]
  exact (embed hν hv).inner_map_map _ _

theorem read_apply {x y : physical hν hv ht} {X Y : Space U (family ν)}
    (hx : placement hν hv ht x = embed hν hv X) (hy : placement hν hv ht y = embed hν hv Y)
    (hXY : operator U (Transfer.whole B hB) X = Y) :
    read hν hv ht hB x = y := by
  apply ext_inner_left ℂ
  intro z
  rw [read,Light.Plane.read_inner,hx,Transfer.intertwine hν hv hB X,hXY,← hy]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
