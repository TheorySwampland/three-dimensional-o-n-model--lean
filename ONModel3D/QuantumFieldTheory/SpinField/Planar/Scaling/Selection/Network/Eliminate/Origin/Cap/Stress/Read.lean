module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local observable moved to a point and tested by separate windows at a
distance. The pairing is an integral of point readings of its radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory QFTInfra.CFT Filter
open QFTInfra.Foundation
open Equator.Rigid (normalizedKernel normalizedLaw)
open Equator.Rigid.Special.Interior (shift shift_raw)
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image)
open Stress.Shear.Net.Window
open Stress.Geometry (radius_smul)
open Stress.Shear.Positive (outside)
open Stress.Insertion.Radial (magnify)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)

/-- Separate windows, farther than `r` from the point `x`. -/
structure Around (a : Block) (x : Point 2) (r : Spacing) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(a.f i)
  separate : Pairwise fun i j => Disjoint (tsupport ⇑(a.f i)) (tsupport ⇑(a.f j))
  far : ∀ i, ∀ y ∈ tsupport ⇑(a.f i), r.val < radius (y - x)

/-- The windows in the coordinates of the ball. -/
def ring (Δ : ℝ) (a : Block) (x : Point 2) (r : Spacing) : Block := a.map (unitTest Δ r x)

/-- The radial vector of windows around a ball. -/
def outer (Q : FieldLaw 2) (Δ : ℝ) (a : Block) (x : Point 2) (r : Spacing) : space Q Δ :=
  radial (normalizedKernel Q) Δ ((ring Δ a x r).invert Δ)

variable {a : Block} {x : Point 2} {r : Spacing}

theorem Around.exterior (h : Around a x r) : Exterior (ring Δ a x r) := by
  refine ⟨fun i => unit_compact Δ r x (h.compact i),fun i y hy => ?_,fun i j hij => ?_⟩
  · have h₁ := h.far i _ (unit_support Δ r x (a.f i) hy)
    rw [add_sub_cancel_right,radius_smul r.property.le] at h₁
    exact (lt_mul_iff_one_lt_right r.property).mp h₁
  exact ((h.separate hij).preimage _).mono (unit_support Δ r x (a.f i)) (unit_support Δ r x (a.f j))

private theorem recenter (f : RealTest) :
    placeTest Δ r 0 (unitTest Δ r x f) = SchwartzMap.compSubConstCLM ℝ (-x) f := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨u,hu⟩ := (Scaling.Dilation.space r).surjective y
  change r.val • u = y at hu
  have h := placeTest_image Δ r 0 (unitTest Δ r x f) u
  rw [add_zero,hu] at h
  rw [h,unit_apply,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos r.property _).ne',hu]
  change _ = f (y - -x)
  rw [sub_neg_eq_add]

private theorem reflected_ring (h : Around a x r) :
    raw s.regular.products (a.map (SchwartzMap.compSubConstCLM ℝ (-x))) =
      reflected s.regular.products Δ 0 r
        ⟨(ring Δ a x r).invert Δ,interior_of_valid (h.exterior.valid Δ)⟩ := by
  change _ = raw _ ((((ring Δ a x r).invert Δ).invert Δ).place Δ r 0)
  rw [Block.invert_twice h.exterior.good Δ]
  refine congrArg (raw s.regular.products) ?_
  simp only [Block.place,Block.map,ring]
  refine congrArg (Block.mk a.n a.l) (funext fun i => ?_)
  exact (recenter (a.f i)).symm

private theorem raw_shift (a : Block) (x : Point 2) :
    shift s x (raw s.regular.products (a.map (SchwartzMap.compSubConstCLM ℝ (-x)))) =
      raw s.regular.products a := by
  rw [shift_raw]
  refine congrArg (raw s.regular.products) ?_
  simp only [Block.map]
  refine congrArg (Block.mk a.n a.l) (funext fun i => SchwartzMap.ext fun y => ?_)
  change a.f i (y - x - -x) = a.f i y
  rw [sub_neg_eq_add,sub_add_cancel]

/-- The pairing is read by the radial vector. -/
theorem shift_inner (h : Around a x r) (X : interior Q 0 r) :
    ⟪shift s x (X : Ambient Q),raw s.regular.products a⟫ = ⟪inward s 0 r X,outer Q Δ a x r⟫ := by
  rw [← raw_shift s a x,LinearIsometry.inner_map_map,reflected_ring s h]
  exact inward_inner s 0 r X _

/-- The radial vector of the windows costs at most their second moment. -/
theorem outer_norm (h : Around a x r) : ‖outer Q Δ a x r‖ ≤ ‖raw s.regular.products a‖ := by
  let z : Atom := ⟨(ring Δ a x r).invert Δ,interior_of_valid (h.exterior.valid Δ)⟩
  have h₁ : ‖reflected s.regular.products Δ 0 r z‖ = ‖raw s.regular.products a‖ := by
    rw [← reflected_ring s h,← raw_shift s a x,LinearIsometry.norm_map]
  have h₂ : ‖placed s.regular.products Δ 0 r z‖ = ‖reflected s.regular.products Δ 0 r z‖ := by
    have := reflected_isometry s.regular.products s.normalized 0 r z z
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at this
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this).symm
  have h₃ := cross s 0 r z z
  have h₄ : ‖outer Q Δ a x r‖^2 ≤ ‖raw s.regular.products a‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    refine (h₃.le.trans (real_inner_le_norm _ _)).trans_eq ?_
    rw [h₂,h₁,sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h₄

include s in
/-- The pairing as an integral over the marks. -/
theorem outer_inner (h : Around a x r) (v : space Q Δ) :
    ⟪v,outer Q Δ a x r⟫ = r.val^3 * ∫ y : Config 2 a.n, mass a.f y *
      Stress.Multiple.Expansion.measure (magneticExtension (normalizedKernel Q)) Δ a.l r.val⁻¹ x y v := by
  have hr : 0 < r.val := r.property
  let e : Config 2 a.n := fun _ => x
  let G (y : Config 2 a.n) : ℝ := mass a.f y *
    ⟪v,outside (normalizedKernel Q) Δ a.l (r.val⁻¹ • (y - e))⟫
  have hd : Module.finrank ℝ (Config 2 a.n) = 3 * a.n := by
    change Module.finrank ℝ (Fin a.n → Fin 3 → ℝ) = _
    simp [Module.finrank_pi_fintype,mul_comm]
  have h₁ : ⟪v,outer Q Δ a x r⟫ = ∫ u : Config 2 a.n, ((r.val^(Δ-3))⁻¹)^a.n * G (r.val • u + e) := by
    refine (exterior_inner s.geometry.conformal v h.exterior).trans ?_
    refine integral_congr_ae (.of_forall fun (u : Config 2 a.n) => ?_)
    have hu : r.val⁻¹ • (r.val • u + e - e) = u := by
      rw [add_sub_cancel_right,inv_smul_smul₀ hr.ne']
    simp only [G,hu]
    rw [← mul_assoc]
    refine congrArg (· * _) ?_
    change (∏ i, unitTest Δ r x (a.f i) (u i)) = _ * ∏ i, a.f i (r.val • u i + x)
    simp only [unit_apply,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h₂ : (∫ u : Config 2 a.n, G (r.val • u + e)) = (r.val^(3*a.n))⁻¹ * ∫ y, G y := by
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Config 2 a.n))
      (fun y => G (y + e)) r.val (hR := hr.le)
    rw [this,hd,integral_add_right_eq_self G e,smul_eq_mul]
  rw [h₁,integral_const_mul,h₂,← mul_assoc,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hm : r.val⁻¹ • (y - e) = magnify r.val⁻¹ (x,y) := rfl
  dsimp only [G]
  rw [hm,Stress.Multiple.Expansion.measure,innerSL_apply_apply,real_inner_smul_left,real_inner_comm]
  change _ = r.val^3 * (mass a.f y * (r.val⁻¹^((a.n:ℝ)*Δ+3) *
    ⟪outside (normalizedKernel Q) Δ a.l (magnify r.val⁻¹ (x,y)),v⟫))
  have hp : ((r.val^(Δ-3))⁻¹)^a.n * (r.val^(3*a.n))⁻¹ = r.val^3 * r.val⁻¹^((a.n:ℝ)*Δ+3) := by
    rw [← Real.rpow_neg hr.le,← Real.rpow_natCast (r.val^(-(Δ-3))),← Real.rpow_mul hr.le,
      ← Real.rpow_natCast r.val (3*a.n),← Real.rpow_neg hr.le,← Real.rpow_add hr,
      Real.inv_rpow hr.le,← Real.rpow_neg hr.le,← Real.rpow_natCast r.val 3,← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  rw [← mul_assoc,hp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
