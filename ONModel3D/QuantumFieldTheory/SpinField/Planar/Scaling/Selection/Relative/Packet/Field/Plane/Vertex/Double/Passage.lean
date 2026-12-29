module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Record
import Mathlib.Tactic.Linarith

/-! Test Kelvin covariance of a positive-side insertion against
any negative-side observation, including the common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
open Plane.Projection (upper lower range)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw unitTest unit_apply)
open Stress.Shear.Net.Packet (inclusion inclusion_dense)
open Current.Lattice.Unique (Within regionSpace regionSpace_mono raw_mem)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x : Point 2} {r R : Spacing}

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "U" => upper normal 0
local notation "V" => lower normal 0

private theorem image_zero_eq (a : Block) : image Δ 0 a = a.invert Δ := by
  rw [image]
  apply congrArg (fun b : Block => b.invert Δ)
  refine congrArg (fun f => Block.mk a.n a.l f) (funext fun i => ?_)
  apply SchwartzMap.ext
  intro y
  change unitTest Δ unit 0 (a.f i) y = a.f i y
  rw [unit_apply]
  simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul,add_zero]

private theorem below_remote (hR : R.val ≤ x 0) : V ⊆ remote x R := by
  intro y hy
  have hn : y 0 < 0 := hy
  have ht := (norm_le_pi_norm (y-x) 0).trans (Collision.norm_le_radius _)
  rw [Real.norm_eq_abs,Pi.sub_apply,Geometry.interaction_radius] at ht
  change R.val < radius (y-x)
  linarith only [ht,hn,hR,neg_le_abs (y 0-x 0)]

private theorem below_words :
    regionSpace s.regular.products V =
      (Submodule.span ℝ (Set.range (fun a : {a : Block // Within V a} =>
        raw s.regular.products a.val))).topologicalClosure := by
  have he : Set.range (fun a : {a : Block // Within V a} => raw s.regular.products a.val) =
      {P | ∃ a : Block, Within V a ∧ P = raw s.regular.products a} := by
    ext P
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  rw [he]
  rfl

theorem inversion_pair_below (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (hx : x ≠ 0) (hR : R.val ≤ x 0) (hr : r.val ≤ (inversion x) 0)
    (F : Punctured s) (hF : AEStronglyMeasurable[info V] F.val μ) :
    ⟪insertion s h z (inversion x) r,(invertObservation s F).val⟫ =
      radius x^6 * ⟪insertion s h z x R,F.val⟫ := by
  let S := regionSpace s.regular.products V
  let I : S →ₗ[ℝ] Punctured s := Submodule.inclusion (regionSpace_mono _ lower_offPole)
  let J := I.mkContinuous 1 (fun X => by simp [I,Submodule.inclusion])
  let T := (invertObservation s).toContinuousLinearEquiv.toContinuousLinearMap.comp J
  let X : S := ⟨F.val,Annulus.region_ae s.regular hF⟩
  change ⟪insertion s h z (inversion x) r,(T X).val⟫ =
    radius x^6 * ⟪insertion s h z x R,X.val⟫
  let W := inclusion (below_words s)
  have hc : Continuous (fun X : S => ⟪insertion s h z (inversion x) r,(T X).val⟫) :=
    continuous_const.inner (continuous_subtypeVal.comp T.continuous)
  refine (inclusion_dense (below_words s)).induction_on
    (p := fun X => ⟪insertion s h z (inversion x) r,(T X).val⟫ =
      radius x^6 * ⟪insertion s h z x R,X.val⟫) X
    (isClosed_eq hc (continuous_const.mul (continuous_const.inner continuous_subtypeVal))) ?_
  intro w
  let A := {a : Block // Within V a}
  let atom (a : A) : S := ⟨raw s.regular.products a.val,raw_mem _ a.property⟩
  have he : W w = ∑ i ∈ w.support, w i • atom i := by
    apply Subtype.ext
    change Finsupp.linearCombination ℝ _ w = _
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul]
    rfl
  have hh (a : A) :
      ⟪insertion s h z (inversion x) r,(T (atom a)).val⟫ =
        radius x^6 * ⟪insertion s h z x R,(atom a).val⟫ := by
    have ha := a.property
    have hg := within_good (ha.mono lower_offPole)
    have hT : (T (atom a)).val = raw s.regular.products (image Δ 0 a.val) := by
      rw [image_zero_eq]
      exact invertObservation_word s _ hg rfl
    rw [hT]
    refine insertion_inversion_word s h ho hz hl hx hg (ha.mono (below_remote hR)) ?_
    rw [image_zero_eq]
    exact (within_invert (fun _ => inversion_lower) lower_offPole ha).mono (below_remote hr)
  change ⟪insertion s h z (inversion x) r,(T (W w)).val⟫ =
    radius x^6 * ⟪insertion s h z x R,(W w).val⟫
  rw [he]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,inner_sum,real_inner_smul_right,hh,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem inversion_pair_forecast (m : Markov μ (info U) (info V) zeroRecord)
    (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (hx : x ≠ 0) (hR : R.val ≤ x 0) (hr : r.val ≤ (inversion x) 0)
    (F : Punctured s) :
    ⟪insertion s h z x R,zeroForecast Q F.val⟫ =
      (radius x^6)⁻¹ * ⟪insertion s h z (inversion x) r,zeroForecast Q (invertObservation s F).val⟫ := by
  have hh := inversion_pair_below s h ho hz hl hx hR hr (fieldForecast s m F)
    ((m.shared _ (Lp.memLp _)).mp (range zeroRecord_le F.val)).2
  rw [invert_forecast s m] at hh
  change ⟪insertion s h z (inversion x) r,zeroForecast Q (invertObservation s F).val⟫ =
    radius x^6 * ⟪insertion s h z x R,zeroForecast Q F.val⟫ at hh
  rw [hh,inv_mul_cancel_left₀ (pow_ne_zero 6 (Geometry.radius_pos hx).ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
