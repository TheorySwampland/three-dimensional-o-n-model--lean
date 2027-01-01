module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic

/-! Use the same enumeration of a separated multiset on the lattice and in the printed word functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Equator.Rigid (axialUnit normalizedKernel Growth)
open Cut (Atom label)
open scoped Topology Classical
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable {w : Multiset (Atom s)} {hν : IsFreeBoundaryState betaChi ν}
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

theorem print_tokens (hL : Mark.Agrees L (normalizedKernel Q) Δ)
    (hQ : Mobius.Table.Symmetric (normalizedKernel Q)) {f : Atom s → Mark.Leg}
    (hd : Source.Distinct f w) :
    L (w.map (Mark.token ℝ ∘ f)).prod =
      (∏ i : Fin w.toList.length, (f (w.toList.get i)).2.1.val^Δ) *
      normalizedKernel Q w.toList.length (fun i => (f (w.toList.get i)).2.2)
        (fun i => (f (w.toList.get i)).1) := by
  have hi : Function.Injective (fun i => (f (w.toList.get i)).1) := hd.interior.2
  rw [hL _ (hd.inside _),← Source.list_word,Mark.encode_word]
  simp only [Flow.fieldAt,Finset.prod_smul,map_smul,smul_eq_mul]
  exact congrArg (_ * ·) (Mobius.Table.value_monic hQ _ hi)

theorem raw_moment (hν : IsFreeBoundaryState betaChi ν)
    (R τ : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (w : Multiset (Atom s)) :
    Short.raw hν τ R T B x w =
      (∏ i : Fin w.toList.length, (axialUnit hν (Short.mesh R τ T B x (w.toList.get i))).val /
        (axialUnit hν (spacing T)).val) *
      ((axialUnit hν (spacing T)).val ^ w.toList.length *
        spinMoment ν (fun i => color x (w.toList.get i))
          (fun i => site R T B x (w.toList.get i))) := by
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (axialUnit hν _).property.ne')]
  unfold Critical.spinMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← Finset.prod_mul_distrib]
  simp only [← Short.field_apply]
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem w.toList (fun u => Short.field hν R τ T B x u σ)]
  exact congrArg (fun y : Multiset (Atom s) =>
    (y.map (fun u => Short.field hν R τ T B x u σ)).prod) (Multiset.coe_toList w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
