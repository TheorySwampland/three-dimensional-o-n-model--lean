module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Cell

/-! Symmetrization of a diagram representation of an equivariant
reader preserves its exact normalization and every exterior pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit

open Network Network.Flow MeasureTheory Critical Finset
open Slot (Mass point)
open Reference (Reader)
open Recovery.Letter.Restart.Symmetry (Signed Group3 bits point_linear point_linear_apply)
open Meet.Restart.Tagged.Omit (transform spatial site_zero)
open Mark.Orbit (push push_point)
open Letter.Packet.Field.Symmetry (Covariant)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {Y : A → Mass F u}
    {T : Reader A} {ρ : Group3 →* Equiv.Perm A}
local notation "G" => Signed (Fin 2)

theorem field_eq (s : G) (ω : Field 2) : field s ω = transform (1,s) ω := by
  have hp : spatial 1 = ContinuousLinearMap.id ℝ (SpinTest 2) := by
    apply ContinuousLinearMap.ext
    intro f
    apply SchwartzMap.ext
    intro x
    change f ((point_linear 1).symm x) = f x
    have he (y) : point_linear 1 y = y := by rw [point_linear_apply,map_one]; rfl
    exact congrArg f ((he _).symm.trans ((point_linear 1).apply_symm_apply x))
  unfold transform Meet.Restart.Tagged.Omit.rotate
  dsimp only
  rw [hp,ContinuousLinearMap.comp_id]
  rfl

theorem covariant (hc : Covariant ρ T) (s : G) (a : A) (ω : Field 2) :
    (T.law (field s⁻¹ ω)).mass (ρ (1,s) a) = (T.law ω).mass a := by
  have he := hc (1,s⁻¹) ω 0 a
  rw [site_zero,Letter.Packet.Field.origin,Letter.Packet.Field.origin] at he
  have hr : ρ (1,s⁻¹) = (ρ (1,s))⁻¹ := by
    rw [← map_inv]
    simp
  rw [hr] at he
  rw [field_eq]
  exact he

theorem vacuum (s : G) :
    push s (Report.vacuum F u η) = Report.vacuum F u η := by
  let w : Slot.Local F u := ⟨Placement.empty,Placement.valid_empty F u⟩
  have ht : Mark.Orbit.turn s w = w :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i)))
  have hp : Mark.Orbit.polarity s w.val = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _
  change push s (point η w) = point η w
  rw [push_point,ht,hp,one_smul]

theorem representation (hr : Represents g η d Y T) (hc : Covariant ρ T)
    (s : G) : Represents g η d (action ρ s Y) T := by
  constructor
  · simp only [action_apply,← map_sum]
    rw [Equiv.sum_comp (ρ (1,s)) Y,hr.total,vacuum]
  intro μ L Z h a
  obtain ⟨W,hw,he⟩ := exterior s⁻¹ h
  rw [action_apply,Mark.Orbit.eval_push,hr.pair _ _ _ hw]
  refine (he _ (reader_square _ T (ρ (1,s) a))).trans ?_
  exact integral_congr_ae (.of_forall fun ω => congrArg (· * Z ω) (covariant hc s a ω))

theorem represented (hr : Represents g η d Y T) (hc : Covariant ρ T) :
    Represents g η d (project ρ Y) T := by
  constructor
  · rw [project_apply]
    simp only [Pi.smul_apply,Finset.sum_apply,← smul_sum]
    rw [sum_comm]
    simp_rw [fun s => (representation hr hc s).total]
    exact mean _
  intro μ L Z h a
  rw [project_apply]
  simp only [Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,
    fun s => (representation hr hc s).pair _ _ _ h a]
  exact mean _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit
end
