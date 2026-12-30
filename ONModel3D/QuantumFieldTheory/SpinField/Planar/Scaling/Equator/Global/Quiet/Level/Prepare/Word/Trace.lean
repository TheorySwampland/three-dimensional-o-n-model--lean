module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit
import Mathlib.Tactic.Linarith

/-! Products of bounded plane readings at ordered angles satisfy the
word estimates. The first and last slots are physical multipliers and a
common shift follows from angular continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space project vacuum vacuum_ae)
open Recovery.Strong.Magnetic (info)
open UniqueCFT.Modular
open scoped Topology

variable {ι : Type*} {X : ι → Field 2 → ℝ}

/-- Product of the rotated real functions before projection. -/
def angleProduct (X : ι → Field 2 → ℝ) (l : List (ℝ × ι)) (w : Field 2) : ℝ :=
  (l.map fun p => X p.2 (tiltField p.1 w)).prod

theorem angleProduct_cons (X : ι → Field 2 → ℝ) (l : List (ℝ × ι)) (a : ℝ) (i : ι) (w : Field 2) :
    angleProduct X ((a,i) :: l) w = X i (tiltField a w) * angleProduct X l w := rfl

theorem angleProduct_append (X : ι → Field 2 → ℝ) (l : List (ℝ × ι)) (a : ℝ) (i : ι) (w : Field 2) :
    angleProduct X (l ++ [(a,i)]) w = X i (tiltField a w) * angleProduct X l w := by
  rw [angleProduct,List.map_append,List.prod_append,mul_comm]
  simp [angleProduct]

theorem angleProduct_shift (X : ι → Field 2 → ℝ) (l : List (ℝ × ι)) (a : ℝ) (w : Field 2) :
    angleProduct X (shift a l) w = angleProduct X l (tiltField a w) := by
  rw [angleProduct,angleProduct,shift,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => by rw [Function.comp_apply,tiltField_add])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {c : ι → ℝ}
    (h : ∀ i, TraceAction M j (c i) (X i))

include h

theorem angleProduct_mem (l : List (ℝ × ι)) : MemLp (angleProduct X l) 2 Q.toMeasure := by
  have hm : Measurable (angleProduct X l) := by
    induction l with
    | nil => exact measurable_const
    | cons p l ih => exact ((h p.2).measurable.comp (tiltField p.1).measurable).mul ih
  refine MemLp.of_bound hm.aestronglyMeasurable (cost c l) (.of_forall fun w => ?_)
  clear hm
  rw [Real.norm_eq_abs]
  induction l with
  | nil => exact (abs_one).le
  | cons p l ih =>
    rw [angleProduct_cons,abs_mul]
    exact mul_le_mul ((h p.2).bound _) ih (abs_nonneg _) (h p.2).nonneg

theorem angleProduct_inside {l : List (ℝ × ι)} {b : ℝ} (hb : b ∈ Ioo 0 π)
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 + b ≤ π) :
    AEStronglyMeasurable[info (tiltSector b)] (angleProduct X l) Q.toMeasure := by
  induction l with
  | nil => exact aestronglyMeasurable_const
  | cons p l ih =>
    have hp := hl _ List.mem_cons_self
    exact ((h p.2).inside p.1 b hp.1 hb hp.2).mul (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- The projected product in the physical Hilbert space. -/
def traceWord (h : ∀ i, TraceAction M j (c i) (X i)) (l : List (ℝ × ι)) : H :=
  j (project Q (lift (angleProduct_mem h l)))

theorem traceWord_nil : traceWord h [] = j (vacuum Q) := by
  have hv : lift (angleProduct_mem h []) = (vacuum Q).val := by
    apply Lp.ext
    filter_upwards [lift_ae (angleProduct_mem h []),vacuum_ae Q] with w h₁ h₂
    rw [h₁,h₂]
    exact Complex.ofReal_one
  rw [traceWord,hv]
  exact congrArg j (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (vacuum Q))

/-- The operator at angle zero acts on every word. -/
theorem traceWord_cons (i : ι) :
    ∃ B ∈ M, IsSelfAdjoint B ∧ ‖B‖ ≤ c i ∧ ∀ l, traceWord h ((0,i) :: l) = B (traceWord h l) := by
  obtain ⟨B,hB,hs,hb,he⟩ := (h i).lower.operator
  refine ⟨B,hB,hs,hb,fun l => (he _ _ ?_).symm⟩
  filter_upwards [lift_ae (angleProduct_mem h ((0,i) :: l)),lift_ae (angleProduct_mem h l)] with w h₁ h₂
  rw [h₁,h₂,angleProduct_cons,tiltField_zero,Complex.ofReal_mul]

theorem traceWord_append (i : ι) :
    ∃ B ∈ M.commutant, IsSelfAdjoint B ∧ ‖B‖ ≤ c i ∧
      ∀ l, traceWord h (l ++ [(π,i)]) = B (traceWord h l) := by
  obtain ⟨B,hB,hs,hb,he⟩ := (h i).upper.operator
  refine ⟨B,hB,hs,hb,fun l => (he _ _ ?_).symm⟩
  filter_upwards [lift_ae (angleProduct_mem h (l ++ [(π,i)])),lift_ae (angleProduct_mem h l)] with w h₁ h₂
  rw [h₁,h₂,angleProduct_append,Complex.ofReal_mul]
  rfl

variable {Ω : H} {hM : Cyclic M Ω} {hM' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

/-- Physical words of the bounded traces. -/
theorem traceWords (hΩ : j (vacuum Q) = Ω) (ha : AngleReach j (standard hM hM') ht) :
    Words (fun t => (unitary (standard hM hM') t).toLinearIsometry) M.commutant Ω c (traceWord h) where
  zero x := by rw [unitary_zero]; rfl
  back := modular_back hM hM'
  nonneg i := (h i).nonneg
  empty := (traceWord_nil h).trans hΩ
  lower i l _ := by
    obtain ⟨B,-,-,hb,he⟩ := traceWord_cons h i
    rw [he]
    exact B.le_of_opNorm_le hb _
  upper i l _ := by
    obtain ⟨B,hB,-,hb,he⟩ := traceWord_append h i
    exact ⟨B,hB,hb,he l⟩
  reach l τ hτ hl hs := by
    have hor : l = [] ∨ ∃ p, p ∈ l := by cases l <;> simp
    rcases hor with rfl | hne
    · rw [show shift τ ([] : List (ℝ × ι)) = [] from rfl,traceWord_nil,hΩ]
      exact ⟨fun _ => Ω,differentiableOn_const _,continuousOn_const,⟨_,fun _ _ _ => le_rfl⟩,
        fun t => (unitary_vacuum hM hM' t).symm,fun t => (unitary_vacuum hM hM' t).symm⟩
    have hle (p : ℝ × ι) (hp : p ∈ l) : p.1 + τ ≤ π :=
      (hs.1 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).2
    obtain ⟨p,hp⟩ := hne
    have hπ : τ ≤ π := by linarith only [hle p hp,(hl.1 p hp).1]
    have hb : τ/2 ∈ Ioo 0 π := ⟨half_pos hτ,(half_lt_self hτ).trans_le hπ⟩
    let F (w : Field 2) : ℂ := angleProduct X l w
    have hf : AEStronglyMeasurable[info (tiltSector (τ/2))] F Q.toMeasure :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (angleProduct_inside h (l := l) hb fun q hq => ⟨(hl.1 q hq).1,by linarith only [hle q hq,hτ]⟩)
    have hf' : AEStronglyMeasurable[info (tiltSector (τ/2))] (F ∘ tiltField (τ/2)) Q.toMeasure := by
      have hm := angleProduct_inside h (l := shift (τ/2) l) hb (fun q hq => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact ⟨add_nonneg (hl.1 r hr).1 hb.1.le,by dsimp only; linarith only [hle r hr]⟩)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).congr
        (.of_forall fun w => congrArg Complex.ofReal (angleProduct_shift X l _ w))
    refine ha.turn ⟨hτ,hπ⟩ hf hf' (lift_ae (angleProduct_mem h l)) ?_
    exact (lift_ae (angleProduct_mem h (shift τ l))).trans
      (.of_forall fun w => congrArg Complex.ofReal (angleProduct_shift X l _ w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
