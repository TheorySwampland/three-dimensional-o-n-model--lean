module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System

/-! An ordinary local tensor with the stated symmetries gains a
strictly positive power of its support radius in the divergence.
All constants are independent of the local tensor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull)
open Insertion.Radial (spatial raised)
open Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    (ho : OrthogonalLaw (normalizedLaw Q)) {a : Spacing}

theorem order (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (R r : Spacing)
    (ha : Insertion.Radial.Regular a.val) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (b : Spacing), b.val ≤ r.val →
      ∀ (X : Family (Ambient Q)) (B : ℝ), (∀ i j, X i j ∈ interior Q 0 b) →
      (∀ i j, ‖X i j‖ ≤ B) → (∀ i j, X i j = X j i) → (∑ i, X i i) = 0 →
      (∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ i j,
        turn s hw hO (X i j) = Parity.rotate O X i j) →
      (∀ d : Fin 2, ∀ i j, pull s ho (color d) (X i j) = X i j) →
      ∀ j, ‖∑ i, speed (Q := Q) (Δ := Δ) R ha i (read s r (X i j))‖ ≤
        C * b.val ^ (3+δ) * B := by
  let G := magneticExtension (normalizedKernel Q)
  let D := fun i => raised G Δ ha.radius i
  obtain ⟨δ,hδ,h⟩ := Parity.cluster hν hS hp hQ hs hc
  let C := R.val⁻¹ * (r.val ^ (3+δ))⁻¹ * (∑ i, ‖D i‖ * 2)
  have hR := R.property
  have hr := r.property
  have hn₀ : 0 ≤ ∑ i, ‖D i‖ * 2 := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨δ,C,hδ,mul_nonneg (mul_nonneg (inv_pos.mpr hR).le
    (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))) hn₀,?_⟩
  intro b hb X B hl hn hv ht hm hi j
  let Y (i j : Fin 3) : interior Q 0 b := ⟨X i j,hl i j⟩
  let v := fun i j => read s b (X i j)
  have he (i j) : v i j = inward s 0 b (Y i j) := read_ball s b (Y i j)
  have ht' : ∑ i, v i i = 0 := by
    simp only [v,← map_sum,ht,map_zero]
  have hm' (O : Tensor) (hO : O.transpose * O = 1) (i j) :
      Insertion.Radial.spatial G Δ O (v i j) = Parity.rotate O v i j := by
    rw [he,← read_turn s hw hO]
    change read s b (turn s hw hO (X i j)) = _
    rw [hm O hO]
    simp only [Parity.rotate,map_sum,map_smul,v]
  have hi' (i j) : Insertion.Radial.Mirror.Internal (v i j) := by
    rw [he]
    exact internal s ho (Y i j) fun d => hi d i j
  let t : Spacing := ⟨b.val/r.val,div_pos b.property hr⟩
  have hu : t.val ≤ 1 := (div_le_one hr).mpr hb
  have hb' : b.val = r.val * t.val := (mul_div_cancel₀ _ hr.ne').symm
  have hl' (i j) : read s r (X i j) = Insertion.Radial.flow G Δ t.val (v i j) := by
    rw [he]
    exact read_nested s r hb' hu (Y i j)
  have hd := h v (fun i j => congrArg (read s b) (hv i j)) ht' hm' hi'
    ha (show Insertion.Radial.UnitRadius t.val from ⟨t.property,hu⟩) j
  have hv' (i j) : ‖v i j‖ ≤ B := by
    rw [he]
    exact (inward_norm s 0 b (Y i j)).trans (hn i j)
  have hh : (∑ i, ‖D i‖ * (2 * ‖v i j‖)) ≤ (∑ i, ‖D i‖ * 2) * B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hv' i j) (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg (D i))).trans_eq (mul_assoc _ _ _).symm
  simp only [hl',speed,smul_apply,← Finset.smul_sum,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hh
    (Real.rpow_nonneg t.property.le _))) (inv_pos.mpr hR).le).trans_eq ?_
  dsimp only [t,C]
  rw [Real.div_rpow b.property.le hr.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
