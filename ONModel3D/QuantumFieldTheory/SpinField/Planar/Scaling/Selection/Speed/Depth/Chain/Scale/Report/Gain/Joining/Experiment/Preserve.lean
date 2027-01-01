module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Right

/-! Correct the right inverse on a prescribed sector before extending to the full low space. The inverse on the other directions need not commute with any rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter
open scoped Topology

namespace Price

variable {V U Z I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {l : Filter I} {P : I → V →L[ℝ] U} {Q : V →L[ℝ] U}
    {A : U →L[ℝ] Z} {E : Z →L[ℝ] U} {B : Z →L[ℝ] V}

def Interior (P : V →L[ℝ] U) (A : U →L[ℝ] Z) (E : Z →L[ℝ] U) (B : Z →L[ℝ] V) :=
  ∀ z, E (A (P (B z))) = P (B z)

omit [FiniteDimensional ℝ U] in
theorem restricted (he : ∀ z, A (E z) = z) (hb : ∀ z, Q (B z) = E z)
    (ht : ∀ x, Tendsto (fun i => P i x) l (𝓝 (Q x))) :
    ∃ D > (0:ℝ), ∀ᶠ i in l, ∃ W : Z →L[ℝ] Z,
      ‖W‖ ≤ D ∧ ∀ z, A (P i (B (W z))) = z := by
  let f := fun i => A.comp ((P i).comp B)
  let J : Z →L[ℝ] Z := ContinuousLinearMap.id ℝ Z
  have hh (z : Z) : Tendsto (fun i => f i (J z)) l (𝓝 z) := by
    have ha := (A.continuous.tendsto _).comp (ht (B z))
    rw [hb,he] at ha
    exact ha
  refine ⟨2*‖J‖+1,by positivity,?_⟩
  filter_upwards [Acceleration.Menu.section_bound J hh] with i hi
  obtain ⟨W,hW,hw⟩ := hi
  exact ⟨W,hW.trans (le_add_of_nonneg_right zero_le_one),hw⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem split {L : V →L[ℝ] U} {W : Z →L[ℝ] Z} {T : U →L[ℝ] V}
    (he : ∀ z, A (E z) = z) (h : Interior L A E B)
    (hw : ∀ z, A (L (B (W z))) = z) (ht : ∀ x, L (T x) = x) :
    let R := (B.comp W).comp A + T.comp (1-E.comp A)
    (∀ x, L (R x) = x) ∧ ∀ z, R (E z) = B (W z) := by
  constructor
  · intro x
    change L (B (W (A x)) + T (x-E (A x))) = x
    rw [map_add,ht,← h (W (A x)),hw,add_comm,sub_add_cancel]
  intro z
  change B (W (A (E z))) + T (E z-E (A (E z))) = _
  rw [he,sub_self,map_zero,add_zero]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
