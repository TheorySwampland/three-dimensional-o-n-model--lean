module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Weyl.Action

/-! The rotated mark. On the time-zero space the rotation of the field carries
products of averaged traces to the products of the rotated traces, and on
the Wightman side the same rotation carries the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set Matrix
open Critical.Rotation (Plane)
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (ImplementsWords mapTests)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Motion)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M} {θ : ℝ}

theorem turnPlane_neg (θ : ℝ) (x : Plane) : turnPlane (-θ) (turnPlane θ x) = x := by
  have hs := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · change turnPlane (-θ) (turnPlane θ x) 0 = x 0
    rw [turnPlane_zero,turnPlane_zero,turnPlane_one,Real.cos_neg,Real.sin_neg]
    linear_combination x 0 * hs
  · change turnPlane (-θ) (turnPlane θ x) 1 = x 1
    rw [turnPlane_one,turnPlane_zero,turnPlane_one,Real.cos_neg,Real.sin_neg]
    linear_combination x 1 * hs

theorem lift_leg (h : Keeps Q (turnField θ)) (i : Fin 2) {F D : RealTest}
    (hF : ∀ y, D y = F (turnMatrix θ *ᵥ y)) :
    h.lift (Color.fieldLeg hm i F) = Color.fieldLeg hm i D := by
  apply Lp.ext
  filter_upwards [h.lift_ae (Color.fieldLeg hm i F),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (Color.fieldLeg_apply hm i F),
    Color.fieldLeg_apply hm i D] with w h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  change ((turnField θ w (componentTest i F) : ℝ) : ℂ) = ((w (componentTest i D) : ℝ) : ℂ)
  rw [turnField_apply]
  refine congrArg (fun f => ((w f : ℝ) : ℂ)) (SchwartzMap.ext fun y => ?_)
  rw [turnTest_apply]
  erw [componentTest_apply,componentTest_apply]
  rw [hF]

/-- The mark whose window is rotated. -/
def Mark.turn (h : Keeps Q (turnField θ)) (b : Mark hm) : Mark hm where
  color := b.color
  temporal := b.temporal
  temporal_smooth := b.temporal_smooth
  temporal_compact := b.temporal_compact
  spatial := b.spatial ∘ turnPlane (-θ)
  spatial_smooth := b.spatial_smooth.comp (turnPlane (-θ)).toContinuousLinearEquiv.contDiff
  spatial_compact := b.spatial_compact.comp_homeomorph (turnPlane (-θ)).toHomeomorph
  spatial_nonneg _ := b.spatial_nonneg _
  spatial_mass := ((turnPlane (-θ)).measurePreserving.integral_comp
    (turnPlane (-θ)).toHomeomorph.measurableEmbedding b.spatial).trans b.spatial_mass
  vector := h.act b.vector
  read := b.read ∘ turnField θ
  measurable := b.measurable.comp h.forward
  real := (h.lift_ae b.vector.val).trans (h.preserving.quasiMeasurePreserving.ae_eq_comp b.real)
  limit := by
    refine ((h.lift.continuous.tendsto _).comp b.limit).congr fun m => ?_
    refine lift_leg h b.color fun y => ?_
    change slabTime m (y 0) * b.spatial (turnPlane (-θ) (Transfer.swap (Reading.event y).2)) =
      slabTime m (Reading.event (turnMatrix θ *ᵥ y)).1 *
        b.spatial (Transfer.swap (Reading.event (turnMatrix θ *ᵥ y)).2)
    rw [event_turn,turnPlane_swap]

/-- The ordered product of averaged marks at one cutoff. -/
def product {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q)) (n : ℕ) (w : List (Mark hm)) :
    space Q →L[ℂ] space Q := (w.map fun b => b.pulse H (level_pos n)).prod

theorem product_slice {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q)) (n : ℕ)
    (T : Traces hm) (w : List Slice) :
    product H n (w.map (Mark.ofSlice T)) = T.productWindow H n w := by
  rw [product,List.map_map]
  rfl

theorem act_product (h : Keeps Q (turnField θ)) {C : ℂ → space Q →L[ℂ] space Q}
    (H : Clock C (vacuum Q))
    (hC : ∀ s : ℝ, 0 < s → ∀ x, h.act (C (s*Complex.I) x) = C (s*Complex.I) (h.act x)) (n : ℕ)
    (w : List (Mark hm)) (x : space Q) :
    h.act (product H n w x) = product H n (w.map (Mark.turn h)) (h.act x) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change h.act (b.pulse H (level_pos n) (product H n w x)) =
      (b.turn h).pulse H (level_pos n) (product H n (w.map (Mark.turn h)) (h.act x))
    rw [← ih]
    exact h.act_pulse (b := b) (d := b.turn h) H hC rfl rfl _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : JointField 2 E (Fin 2)}

/-- A motion that rotates the fields carries words of marks to rotated words. -/
theorem word_turn (h : Keeps Q (turnField θ)) {U : Motion E} (hU : ImplementsWords A U (rotate θ))
    (w : List (Mark hm)) :
    U (A.vector (w.map Mark.entry)) = A.vector ((w.map (Mark.turn h)).map Mark.entry) := by
  obtain ⟨σ,hw,hσ,-⟩ := hU
  rw [hw]
  refine congrArg A.vector ?_
  simp only [mapTests,List.map_map]
  refine List.map_congr_left fun b _ => Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  obtain ⟨y,rfl⟩ : ∃ y, turnMatrix θ *ᵥ y = x :=
    ⟨turnMatrix (-θ) *ᵥ x,by rw [mulVec_mulVec,mul_eq_one_comm.mp (turnMatrix_neg θ),one_mulVec]⟩
  have hp : turnMatrix θ *ᵥ y = wedgeCoordinates.symm (rotate θ (wedgeCoordinates y)) := by
    apply wedgeCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,wedgeCoordinates_apply,wedgeCoordinates_apply,
      Dilation.rotate_apply]
    simp only [ofSpaceTime,turnMatrix,mulVec,dotProduct,Fin.sum_univ_three,Prod.mk.injEq]
    simp
    exact ⟨by ring,by ring,by ring⟩
  change σ (JointField.complexify b.test) (turnMatrix θ *ᵥ y) =
    JointField.complexify (b.turn h).test (turnMatrix θ *ᵥ y)
  rw [hp,hσ,ContinuousLinearEquiv.symm_apply_apply,← hp]
  change ((b.test y : ℝ) : ℂ) = (((b.turn h).test (turnMatrix θ *ᵥ y) : ℝ) : ℂ)
  refine congrArg _ ?_
  rw [Mark.test,Mark.test,Transfer.separatedTest_apply,Transfer.separatedTest_apply,event_turn,
    turnMatrix_time]
  change _ = b.temporal (y 0) * b.spatial (turnPlane (-θ) (turnPlane θ (Reading.event y).2))
  refine congrArg (b.temporal (y 0) * b.spatial ·) ?_
  rw [turnPlane_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
