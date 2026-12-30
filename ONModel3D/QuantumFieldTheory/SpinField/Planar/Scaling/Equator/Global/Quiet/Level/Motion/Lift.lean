module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Geometric.Range

/-! A change of record preserves real bounded readings and carries their
multipliers. Thus any motion with this action on the magnetic image
normalizes the plane multipliers there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Filter MeasureTheory Set QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_mono info_le record measurable_record)
open Planar.Recovery.Plane (space vacuum vacuum_ae)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped InnerProductSpace

open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply mul_ae exists_bounded_representative)
open UniqueCFT.Entropy.Kosaki (realPart realPart_mem)
open UniqueCFT.Geometry.Wedge (Motion)
open Thermal.Dose.Transport.Physical (Composes)

namespace Change

variable {Q : FieldLaw 2} {D : Set (Point 2)} (R : Change Q D)

private theorem multiplier_ae (F : Field 2 → ℝ) (hF : Measurable[zeroRecord] F)
    (hb : ∀ ω, |F ω| ≤ 1) (x : space Q) :
    ⇑(multiplier Q F hF hb x).val =ᵐ[Q.toMeasure] fun ω => (F ω : ℂ) * x.val ω := by
  rw [multiplier_apply]
  exact mul_ae _ _ _ _ _

/-- A bounded real reading of the plane becomes another such reading. -/
theorem bounded (F : Field 2 → ℝ) (hF : Measurable[zeroRecord] F) (hb : ∀ ω, |F ω| ≤ 1) :
    ∃ G : Field 2 → ℝ, Measurable[zeroRecord] G ∧ (∀ ω, |G ω| ≤ 1) ∧
      R.Pairs (fun ω => (F ω : ℂ)) (fun ω => (G ω : ℂ)) := by
  let x := multiplier Q F hF hb (vacuum Q)
  let y := R.act x
  have hx : ⇑x.val =ᵐ[Q.toMeasure] fun ω => (F ω : ℂ) := by
    filter_upwards [multiplier_ae F hF hb (vacuum Q),vacuum_ae Q] with ω h₁ h₂
    exact h₁.trans (by rw [h₂,mul_one])
  have hy : R.Pairs (fun ω => (F ω : ℂ)) y.val := (R.pairs_act x).congr hx .rfl
  have hb' : ∀ᵐ ω ∂Q.toMeasure, |(y.val ω).re| ≤ 1 := by
    refine hy.ae (p := fun z => |z.re| ≤ 1)
      (measurableSet_le Complex.continuous_re.abs.measurable measurable_const) ?_
    exact .of_forall fun ω => hb ω
  have hr : ⇑(realPart y.val) =ᵐ[Q.toMeasure] fun ω => (y.val ω).re := Complex.reCLM.coeFn_compLp' _
  obtain ⟨G,hG,hg,he⟩ := exists_bounded_representative Q _ (realPart_mem y.property)
    (by filter_upwards [hr,hb'] with ω h₁ h₂; rwa [h₁])
  refine ⟨G,hG,hg,(hy.comp (f := fun z => (z.re : ℂ))
    (Complex.continuous_ofReal.comp Complex.continuous_re).measurable).congr .rfl ?_⟩
  exact (hr.symm.trans he).fun_comp Complex.ofReal

theorem multiplier_change (F : Field 2 → ℝ) (hF : Measurable[zeroRecord] F) (hb : ∀ ω, |F ω| ≤ 1) :
    ∃ G hG hg, ∀ x, multiplier Q F hF hb (R.act x) = R.act (multiplier Q G hG hg x) := by
  obtain ⟨G,hG,hg,h⟩ := R.bounded F hF hb
  refine ⟨G,hG,hg,fun x => Subtype.ext (Lp.ext (Pairs.unique ?_ (R.pairs_act _)))⟩
  exact (h.symm.combine (R.pairs_act x) (f := (· * ·))
    (continuous_fst.mul continuous_snd).measurable).congr
      (multiplier_ae G hG hg x).symm (multiplier_ae F hF hb _).symm

/-- The criterion for the geometric action on the magnetic image. -/
theorem composes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {w : Motion H} (h : ∀ x, w (j x) = j (R.act x)) :
    Composes j w := ⟨R.act,h,R.multiplier_change⟩

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
