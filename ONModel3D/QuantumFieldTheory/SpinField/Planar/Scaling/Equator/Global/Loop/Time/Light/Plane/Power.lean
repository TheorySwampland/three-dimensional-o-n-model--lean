module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb

/-! # Arbitrary row-dependent powers of the actual transfer

No common upper bound on the number of lattice steps is needed. The
iteration is made at a fixed row, before the scale limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra

variable {A : Whole ν →L[ℂ] Whole ν}

private theorem transfer_error_next (ha : ‖A‖ ≤ 1) (p : Index)
    (x : Whole ν) (y : Wave.Layer p) :
    ‖transfer A p y - restrict ν p (A x)‖ ≤
      ‖y - restrict ν p x‖ + ‖(restrict ν p).adjoint (restrict ν p x) - x‖ := by
  have hm := norm_sub_le_norm_sub_add_norm_sub (transfer A p y)
    (transfer A p (restrict ν p x)) (restrict ν p (A x))
  refine hm.trans (add_le_add ?_ (transfer_error A p ha x))
  rw [← map_sub]
  exact ((transfer A p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((transfer_norm A p).trans ha))

set_option maxHeartbeats 440000 in
theorem transfer_power (hν : IsFreeBoundaryState betaChi ν) (ha : ‖A‖ ≤ 1)
    (l : Filter ℕ) (x : Whole ν) (m : ℕ) :
    Tendsto (fun p => ‖(transfer A p ^ m) (restrict ν p x) - restrict ν p ((A ^ m) x)‖)
      (mesh l) (𝓝 0) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    let y := (A ^ m) x
    have ht := ih.add (tendsto_iff_norm_sub_tendsto_zero.mp (return_limit hν l y))
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    have hb := transfer_error_next (A := A) ha p ((A ^ m) x) ((transfer A p ^ m) (restrict ν p x))
    simpa only [pow_succ',mul_apply_eq_comp,y] using hb

def wholePower (A : Whole ν →L[ℂ] Whole ν) (ha : ‖A‖ ≤ 1) (m : ℕ → ℕ) :
    operators (family ν) :=
  ⟨fun i => A ^ m i, 1, fun _ => Energy.contract_pow ha _⟩

def layerPower (A : Whole ν →L[ℂ] Whole ν) (ha : ‖A‖ ≤ 1) (m : ℕ → ℕ) :
    operators Wave.Layer :=
  ⟨fun p => transfer A p ^ m p.1,1,fun p => Energy.contract_pow ((transfer_norm A p).trans ha) _⟩

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem power_vector (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ha : ‖A‖ ≤ 1) (m : ℕ → ℕ) (x : sections (family ν)) :
    operator V (layerPower A ha m) (embed hν hv (vector U x)) =
      embed hν hv (operator U (wholePower A ha m) (vector U x)) := by
  rw [embed_vector,operator_vector,operator_vector,embed_vector]
  apply vector_of_row_error hv
  intro i
  refine (transfer_power hν ha (pure i) (x.val i) (m i)).congr' ?_
  refine eventually_mesh.mpr (eventually_pure.mpr ?_)
  refine .of_forall fun n => .of_forall fun k => ?_
  simp only [act_apply,push_apply,layerPower,wholePower]

theorem power_embed (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ha : ‖A‖ ≤ 1) (m : ℕ → ℕ) (x : Ultra.Space U (family ν)) :
    operator V (layerPower A ha m) (embed hν hv x) =
      embed hν hv (operator U (wholePower A ha m) x) :=
  (dense_vector U (E := family ν)).induction_on (p := fun y =>
    operator V (layerPower A ha m) (embed hν hv y) =
      embed hν hv (operator U (wholePower A ha m) y)) x
    (isClosed_eq ((operator V (layerPower A ha m)).continuous.comp (embed hν hv).continuous)
      ((embed hν hv).continuous.comp (operator U (wholePower A ha m)).continuous))
    (power_vector hν hv ha m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
