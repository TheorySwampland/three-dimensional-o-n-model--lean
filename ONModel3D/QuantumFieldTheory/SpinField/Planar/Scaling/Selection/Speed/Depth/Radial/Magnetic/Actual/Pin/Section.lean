module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling.Stationary
import Mathlib.Tactic.Abel

/-! Invariant sections for readings of the block operator. The
section error is corrected only in the common kernel, where the
operator contracts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

variable {H X U : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {Q : H →L[ℝ] U} {A : U →L[ℝ] U} {t : ℝ}

/-- The neutral and expanding readings exhaust the obstruction
to strict forward contraction. -/
structure Bands (T : H →L[ℝ] H) (P : H →L[ℝ] X) (Q : H →L[ℝ] U)
    (A : U →L[ℝ] U) (t : ℝ) : Prop where
  center : ∀ z, P (T z) = P z
  reverse : ∀ z, A (Q (T z)) = Q z
  inj : Function.Injective A
  back : ‖A‖ < 1
  pos : 0 ≤ t
  small : t < 1
  contract : ∀ z, P z = 0 → Q z = 0 → ‖T z‖ ≤ t * ‖z‖

/-- A joint section, before or after the invariant correction. -/
structure Lifts (P : H →L[ℝ] X) (Q : H →L[ℝ] U) (I : X →L[ℝ] H) (J : U →L[ℝ] H) :
    Prop where
  central : ∀ x, P (I x) = x
  lower : ∀ x, Q (I x) = 0
  upper : ∀ u, P (J u) = 0
  expanding : ∀ u, Q (J u) = u

def high (P : H →L[ℝ] X) (Q : H →L[ℝ] U) : Submodule ℝ H :=
  P.toLinearMap.ker ⊓ Q.toLinearMap.ker

theorem mem_high {z : H} : z ∈ high P Q ↔ P z = 0 ∧ Q z = 0 := Iff.rfl

variable (h : Bands T P Q A t)

def Bands.step : high P Q →L[ℝ] high P Q :=
  (T.comp (high P Q).subtypeL).codRestrict _ fun z => by
    obtain ⟨hp,hq⟩ := mem_high.mp z.property
    refine mem_high.mpr ⟨(h.center z).trans hp,h.inj ?_⟩
    exact (h.reverse z).trans (hq.trans (map_zero A).symm)

theorem Bands.step_small : ‖h.step‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ h.pos fun z => ?_) h.small
  obtain ⟨hp,hq⟩ := mem_high.mp z.property
  exact h.contract z hp hq

variable [CompleteSpace H] {I : X →L[ℝ] H} {J : U →L[ℝ] H}

include h in
theorem Bands.correct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : E →L[ℝ] E} (hc : ‖C‖ ≤ 1) (B : E →L[ℝ] H)
    (hb : ∀ z, T (B (C z)) - B z ∈ high P Q) :
    ∃ D : E →L[ℝ] H, (∀ z, D z - B z ∈ high P Q) ∧ ∀ z, T (D (C z)) = D z := by
  have hs : IsClosed (high P Q : Set H) := P.isClosed_ker.inter Q.isClosed_ker
  let _ : CompleteSpace (high P Q) := hs.completeSpace_coe
  let L := (T.comp (B.comp C) - B).codRestrict (high P Q) hb
  obtain ⟨Y,hY⟩ := Meet.Coupling.solve hc h.step_small L
  refine ⟨B + (high P Q).subtypeL.comp Y,fun z => ?_,fun z => ?_⟩
  · change B z + (Y z).val - B z ∈ _
    rw [add_sub_cancel_left]
    exact (Y z).property
  · have he : (Y z).val = (T (B (C z)) - B z) + T (Y (C z)).val :=
      congrArg Subtype.val (hY z)
    change T (B (C z) + (Y (C z)).val) = B z + (Y z).val
    rw [map_add,he]
    abel

include h in
theorem Bands.sections (b : Lifts P Q I J) :
    ∃ (I' : X →L[ℝ] H) (J' : U →L[ℝ] H), Lifts P Q I' J' ∧
      (∀ x, T (I' x) = I' x) ∧ ∀ u, T (J' (A u)) = J' u := by
  obtain ⟨I',hi,hi'⟩ := h.correct (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)) I
    (fun x => mem_high.mpr (by
      change P (T (I x) - I x) = 0 ∧ Q (T (I x) - I x) = 0
      rw [map_sub,map_sub,h.center,sub_self,b.lower,sub_zero]
      exact ⟨rfl,h.inj ((h.reverse _).trans ((b.lower _).trans (map_zero A).symm))⟩))
  obtain ⟨J',hj,hj'⟩ := h.correct h.back.le J (fun u => mem_high.mpr (by
    rw [map_sub,map_sub,h.center,b.upper,b.upper,sub_self,sub_eq_zero]
    exact ⟨rfl,h.inj (by rw [h.reverse,b.expanding,b.expanding])⟩))
  refine ⟨I',J',⟨fun x => ?_,fun x => ?_,fun u => ?_,fun u => ?_⟩,hi',hj'⟩
  · exact (sub_eq_zero.mp ((map_sub P _ _).symm.trans (mem_high.mp (hi x)).1)).trans (b.central x)
  · exact (sub_eq_zero.mp ((map_sub Q _ _).symm.trans (mem_high.mp (hi x)).2)).trans (b.lower x)
  · exact (sub_eq_zero.mp ((map_sub P _ _).symm.trans (mem_high.mp (hj u)).1)).trans (b.upper u)
  · exact (sub_eq_zero.mp ((map_sub Q _ _).symm.trans (mem_high.mp (hj u)).2)).trans (b.expanding u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
