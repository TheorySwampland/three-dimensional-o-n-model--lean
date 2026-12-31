module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow

/-! The exact insertion factor on separated words. The first point lies
at radius one half and the other points are shrunk by one quarter.
The change of variables is the one used for the ordinary radial flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress Planar.Stress.Geometry
open Multiple.Expansion.Window
open Insertion.Radial (energy state flow vector vector_eq_state flow_symm)
open Insertion.Radial.Buffer (shrink)
open Uniqueness.Rank.Radial.Wall (quarter)
open Dose.Leg
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ : ℝ} {n : ℕ}
    {f : Fin n → RealTest} {z : Point 2} {t : Spacing}
    (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : NonGaussian.Pairing.WordBound Q)

include h hw in
theorem front_action (l : Fin n → Fin 2) (hf : Valid f) (hz : radius z = 1/2) :
    front (magneticExtension r.K) Δ l (placeTest Δ quarter 0 ∘ f) z =
      ((1/2:ℝ)^Δ)⁻¹ • Insert.action r.K Δ hz (window (magneticExtension r.K) Δ l f) := by
  rw [front,window,← (Insert.action r.K Δ hz).integral_comp_comm
    (integrable h.conformal l hf),integral_scale _ quarter,← integral_smul,← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Function.comp_apply,Pi.smul_apply,placeTest_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_smul,map_smul]
  have he : quarter.val^(3*n) * (quarter.val^(Δ-3))^n = energy Δ n shrink := by
    rw [pow_mul,← mul_pow,← Real.rpow_natCast quarter.val 3,← Real.rpow_add quarter.property,
      show ((3:ℕ):ℝ) + (Δ-3) = Δ by push_cast; ring]
    rfl
  rw [← mul_assoc,he]
  by_cases hy : (∏ i, f i (y i)) = 0
  · simp [hy]
  have hg := hf.good (x := y) fun i =>
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _))
  have hv : state (magneticExtension r.K) Δ l y =
      vector (magneticExtension r.K) Δ (hg.word l) :=
    (vector_eq_state _ _ (hg.word l)).symm
  rw [hv,Insert.action_word r h hw,Insertion.Radial.Buffer.mass,hz,vector_eq_state,
    smul_smul]
  have hm : 0 < (1/2:ℝ)^Δ := by positivity
  rw [mul_assoc _ _ (_ * _),mul_left_comm _ (∏ i, f i (y i)),
    inv_mul_cancel_left₀ hm.ne',mul_comm (energy Δ n shrink)]
  rfl

def ratio (t : Spacing) : Spacing := ⟨4/t.val,div_pos (by norm_num) t.property⟩

theorem ratio_le (ht : 4 ≤ t.val) : (ratio t).val ≤ 1 := (div_le_one t.property).mpr ht

def narrow (Δ : ℝ) (t : Spacing) (w : Word) :=
  placeTest Δ (Bond.Single.reciprocalScale t) 0 ∘ w.f

theorem narrow_valid (Δ : ℝ) (ht : 4 ≤ t.val) (w : Word) : Valid (narrow Δ t w) := by
  have hs : (Bond.Single.reciprocalScale t).val ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith only [ht])
  exact Uniqueness.Rank.Radial.Wall.Read.scale_valid
    (Table.ofWords_valid (fun _ : _root_.Unit => w) (fun _ => 1)) Δ hs ()

theorem narrow_small (Δ : ℝ) (ht : 4 ≤ t.val) (w : Word) : Small (narrow Δ t w) := by
  intro i x hx
  obtain ⟨y,hy,rfl⟩ := Planar.Recovery.Layer.Match.Sphere.scale_support
    Δ (Bond.Single.reciprocalScale t) (w.valid.compact i) hx
  change radius (t.val⁻¹ • y) < 1/4
  rw [radius_smul (inv_nonneg.mpr t.property.le),inv_mul_eq_div,div_lt_div_iff₀
    t.property (by norm_num : (0:ℝ) < 4)]
  linarith only [ht,(w.valid.inside i y hy).2]

include h hw in
theorem narrow_action (ht : 4 ≤ t.val) (w : Word) (hz : radius z = 1/2)
    (x : Magnetic r.K Δ) :
    ⟪x,front (magneticExtension r.K) Δ w.l (narrow Δ t w) z⟫_ℝ =
    ⟪flow (magneticExtension r.K) Δ (ratio t).val
      (((1/2:ℝ)^Δ)⁻¹ • Insert.action r.K Δ hz x),
      w.vector (magneticExtension r.K) Δ⟫_ℝ := by
  have hf : Valid (placeTest Δ (ratio t) 0 ∘ w.f) :=
    Uniqueness.Rank.Radial.Wall.Read.scale_valid
      (Table.ofWords_valid (fun _ : _root_.Unit => w) (fun _ => 1)) Δ (ratio_le ht) ()
  have he : width quarter (ratio t) = Bond.Single.reciprocalScale t := by
    apply Subtype.ext
    change 1/4 * (4/t.val) = t.val⁻¹
    ring
  have hn : narrow Δ t w = placeTest Δ quarter 0 ∘ (placeTest Δ (ratio t) 0 ∘ w.f) := by
    funext i
    simp only [narrow,Function.comp_apply,placeTest_comp,smul_zero,add_zero,he]
  rw [hn,front_action r h hw _ hf hz,placed_window h.conformal h.bounded
    (ratio_le ht) _ w.valid,flow_symm h.conformal h.bounded ⟨(ratio t).property,ratio_le ht⟩,
    real_inner_smul_right,real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_right,
    Insert.self_adjoint r h hw]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
