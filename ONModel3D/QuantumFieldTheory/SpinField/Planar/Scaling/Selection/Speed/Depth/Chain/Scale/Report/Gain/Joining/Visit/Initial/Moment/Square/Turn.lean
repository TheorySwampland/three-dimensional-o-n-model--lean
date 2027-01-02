module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Projected

/-! Move the signed rotation onto the original view before changing measure.
Only the original law needs the signed symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Network Network.Flow Finset Critical
open Flow.Slot (Local Mass)
open Reference (Reader)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Y : A → Mass F u} {T : Reader A} {H Z : Field 2 → ℝ}
    {v : Field 2 → Field 2} {L : Table.Map (Local F u)}

open Recovery.Letter.Restart.Symmetry (Signed Group3)
open Letter.Packet.Field.Symmetry (Covariant)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
variable {ρ : Group3 →* Equiv.Perm A}

open Initial.Orbit (field action action_apply project project_apply mean)

theorem PolynomialPair.turn (hp : PolynomialPair g η d μ v H Z L) (s : Signed (Fin 2)) :
    PolynomialPair g η d μ (field s ∘ v) H Z (Mark.Orbit.pull s L) := by
  intro k c f hf
  have he (ω : Field 2) (i) := Initial.Orbit.component s (v ω) (c i) (f (c i))
  simp_rw [Initial.Orbit.reading s g η d L c f]
  rw [integral_const_mul,hp _ _ (fun j => f (s.perm.symm j)) (fun _ => hf _),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  simp_rw [he]
  rw [prod_mul_distrib,mul_assoc]

theorem ReaderPair.projected (hr : ReaderPair g η d μ Y T)
    (hc : Covariant ρ T) (ho : SignedLaw μ) :
    ReaderPair g η d μ (Initial.Orbit.project ρ Y) T := by
  intro v hv H Z hH hZ L hp a
  have he (s : Signed (Fin 2)) :
      N.eval _ (Initial.Orbit.action ρ s Y a) L =
        ∫ ω, (T.law (v ω)).mass a * (H ω * Z ω) ∂μ.toMeasure := by
    rw [action_apply,Mark.Orbit.eval_push]
    have hv' : MeasurePreserving (field s⁻¹ ∘ v) μ.toMeasure μ.toMeasure :=
      (ho.preserving s⁻¹).comp hv
    refine (hr _ hv' H Z hH hZ _ (hp.turn s⁻¹) _).trans ?_
    exact integral_congr_ae (.of_forall fun ω => congrArg (· * (H ω * Z ω))
      (Initial.Orbit.covariant hc s a (v ω)))
  rw [project_apply]
  simp only [Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,he]
  exact mean _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
