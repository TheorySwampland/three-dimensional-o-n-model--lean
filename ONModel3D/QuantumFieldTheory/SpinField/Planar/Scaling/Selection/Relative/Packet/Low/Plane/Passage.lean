module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith

/-! The covariance of a low insertion above the plane extends to every
observation below it and then to the common record. Punctured words
are dense in each of these regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Stress
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane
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

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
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

theorem emission_below (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hx : x ≠ 0) (hR : R.val ≤ x 0) (hr : r.val ≤ (inversion x) 0)
    (F : Punctured s) (hF : AEStronglyMeasurable[info V] F.val μ) :
    ⟪emission s h d z (inversion x) r,(invertObservation s F).val⟫ =
      radius x^(2*d) * ⟪emission s h d z x R,F.val⟫ := by
  let S := regionSpace s.regular.products V
  let I : S →ₗ[ℝ] Punctured s := Submodule.inclusion (regionSpace_mono _ lower_offPole)
  let J := I.mkContinuous 1 (fun X => by simp [I,Submodule.inclusion])
  let T := (invertObservation s).toContinuousLinearEquiv.toContinuousLinearMap.comp J
  let X : S := ⟨F.val,Annulus.region_ae s.regular hF⟩
  change ⟪emission s h d z (inversion x) r,(T X).val⟫ =
    radius x^(2*d) * ⟪emission s h d z x R,X.val⟫
  let W := inclusion (below_words s)
  have hc : Continuous (fun X : S => ⟪emission s h d z (inversion x) r,(T X).val⟫) :=
    continuous_const.inner (continuous_subtypeVal.comp T.continuous)
  refine (inclusion_dense (below_words s)).induction_on
    (p := fun X => ⟪emission s h d z (inversion x) r,(T X).val⟫ =
      radius x^(2*d) * ⟪emission s h d z x R,X.val⟫) X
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
      ⟪emission s h d z (inversion x) r,(T (atom a)).val⟫ =
        radius x^(2*d) * ⟪emission s h d z x R,(atom a).val⟫ := by
    have ha := a.property
    have hg := within_good (ha.mono lower_offPole)
    have hT : (T (atom a)).val = raw s.regular.products (image Δ 0 a.val) := by
      rw [image_zero_eq]
      exact invertObservation_word s _ hg rfl
    rw [hT]
    refine emission_inversion_word s h ho hd hz hl hx hg (ha.mono (below_remote hR)) ?_
    rw [image_zero_eq]
    exact (within_invert (fun _ => inversion_lower) lower_offPole ha).mono (below_remote hr)
  change ⟪emission s h d z (inversion x) r,(T (W w)).val⟫ =
    radius x^(2*d) * ⟪emission s h d z x R,(W w).val⟫
  rw [he]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,inner_sum,real_inner_smul_right,hh,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem emission_forecast (m : Markov μ (info U) (info V) zeroRecord)
    (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (hx : x ≠ 0) (hR : R.val ≤ x 0) (hr : r.val ≤ (inversion x) 0)
    (F : Punctured s) :
    ⟪emission s h d z x R,zeroForecast Q F.val⟫ =
      (radius x^(2*d))⁻¹ * ⟪emission s h d z (inversion x) r,zeroForecast Q (invertObservation s F).val⟫ := by
  have hh := emission_below s h ho hd hz hl hx hR hr (fieldForecast s m F)
    ((m.shared _ (Lp.memLp _)).mp (range zeroRecord_le F.val)).2
  rw [invert_forecast s m] at hh
  change ⟪emission s h d z (inversion x) r,zeroForecast Q (invertObservation s F).val⟫ =
    radius x^(2*d) * ⟪emission s h d z x R,zeroForecast Q F.val⟫ at hh
  rw [hh,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (Geometry.radius_pos hx) (2*d)).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
