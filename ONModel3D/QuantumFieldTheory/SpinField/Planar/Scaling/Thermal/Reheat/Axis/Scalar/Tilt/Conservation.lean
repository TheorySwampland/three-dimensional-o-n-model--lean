module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Spanning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Transport

/-! Two tilted time normals in each transverse coordinate plane
recover the full divergence against a separated magnetic pair.
The exceptional coordinate planes have zero volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation Matrix
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

def pairTensor (F : Entries) (r : ℝ) : TwoTensor :=
  F 2 (fun _ => 0) ![0,axisPoint r]

structure PairLaw (F : Entries) (r : ℝ) : Prop where
  regular : ∀ x, x ≠ 0 → x ≠ axisPoint r →
    ∀ i j, ContDiffAt ℝ 1 (pairTensor F r i j) x
  trace : ∀ x, x ≠ 0 → x ≠ axisPoint r → (∑ i, pairTensor F r i i x) = 0
  turns : ∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 →
    ∀ (x d z : Point 2), z ≠ 0 → z ≠ axisPoint r → ∀ i j,
      F 2 (fun _ => 0) (fun k => O.mulVec (![0,axisPoint r] k - x) + d)
        i j (O.mulVec (z-x) + d) =
      ∑ a, ∑ b, O i a * O j b * pairTensor F r a b z

variable {F : Entries} {r : ℝ} (L : PairLaw F r)

include L

theorem PairLaw.normal {x : Point 2} (hx : x ≠ 0) (hy : x ≠ axisPoint r)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O.transpose * O = 1)
    {t : ℝ} (hp : Rotation.Positive 0
      (fun i : Fin 2 => O.mulVec (![0,axisPoint r] i - x) + axisPoint (-t))) :
    divergence F t ⟨2,fun _ => 0,_,hp⟩ =
      (-(O.mulVec (contraction (pairTensor F r) x) 0) : ℝ) := by
  let d := axisPoint (-t)
  let T := F 2 (fun _ => 0) (fun k => O.mulVec (![0,axisPoint r] k - x) + d)
  let φ (z : Point 2) := O.transpose.mulVec (z-d) + x
  have hm : Continuous φ := by
    let A : Point 2 →L[ℝ] Point 2 := O.transpose.mulVecLin.toContinuousLinearMap
    exact (A.continuous.comp (continuous_id.sub continuous_const)).add continuous_const
  have hd : φ d = x := by simp [φ]
  have he : contraction T d = O.mulVec (contraction (pairTensor F r) x) := by
    refine contraction_transport hO
      (fun i j => (L.regular x hx hy i j).differentiableAt one_ne_zero) fun i j => ?_
    filter_upwards [hm.continuousAt.eventually_ne (hd.trans_ne hx),
      hm.continuousAt.eventually_ne (hd.trans_ne hy)] with z hz hz'
    have ha := L.turns O hO x d (φ z) hz hz' i j
    have hb : O.mulVec (φ z - x) + d = z := by
      unfold φ
      rw [add_sub_cancel_right,mulVec_mulVec,mul_eq_one_comm.mp hO,
        one_mulVec,sub_add_cancel]
    rw [hb] at ha
    exact ha
  rw [← he]
  rfl

theorem PairLaw.conserved (hr : 0 < r)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0) :
    ∀ᵐ x : Point 2, contraction (pairTensor F r) x = 0 := by
  have h (j : Fin 3) : ∀ᵐ x : Point 2, x j ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j 0
  filter_upwards [ae_all_iff.mpr h] with x hx
  have hu : x ≠ 0 := fun he => hx 1 (congrFun he 1)
  have hv : x ≠ axisPoint r := by
    intro he
    apply hx 1
    simp [he,axisPoint]
  apply tilt_spanning r hr x _ (fun j _ => hx j)
  intro O hO t ht hp
  have he := (L.normal hu hv O hO hp).symm.trans (hz t ht _)
  simpa using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
