module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Rigid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recursion in units of the wall. The elimination uses templates in
a ball of radius `R` below the wall of its outer readings, so states on
the wall are first contracted by `R` before they are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Filter Finset Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (average average_mem average_fixed average_flow
  fixed fixedEigen mem_eigen mem_fixed)
open Selection.Network (Renew.remainder)
open Selection.Network.Eliminate (low step one_step)
open Stress.Insertion.Radial (Band Eigen Lowest UnitRadius flow flow_contract flow_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology RealInnerProductSpace Ring

variable {Q : FieldLaw 2} {Δ p : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {m : ℕ}
local notation "G" => magneticExtension (normalizedKernel Q)

/-- Rows which read a contracted state. -/
def wideRow (R : Spacing) (g : space Q Δ →L[ℝ] low Q Δ p) : space Q Δ →L[ℝ] low Q Δ p :=
  g.comp (flow G Δ R.val)

theorem wideRow_apply (R : Spacing) (g : space Q Δ →L[ℝ] low Q Δ p) (z : space Q Δ) :
    wideRow R g z = g (flow G Δ R.val z) := by
  unfold wideRow
  rw [ContinuousLinearMap.comp_apply]

theorem wide_channel {R : Spacing} {f f' : low Q Δ p →L[ℝ] space Q Δ}
    {g : space Q Δ →L[ℝ] low Q Δ p} (hf : ∀ x, flow G Δ R.val (f' x) = f x) :
    (wideRow R g).comp f' = g.comp f := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply,wideRow_apply,hf,ContinuousLinearMap.comp_apply]

theorem wide_coefficient [FiniteDimensional ℝ (low Q Δ p)] {R : Spacing}
    {f f' : low Q Δ p →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] low Q Δ p}
    (hf : ∀ x, flow G Δ R.val (f' x) = f x) (z : space Q Δ) :
    coefficientMap f' (wideRow R g) z = coefficientMap f g (flow G Δ R.val z) := by
  unfold coefficientMap
  rw [wide_channel hf,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,wideRow_apply]

variable {ν : Collision.State} (a : Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Sample ν
    (normalizedKernel Q)) {v : space Q Δ}

/-- The rate of one step in units of the wall. -/
def wideRate (R : Spacing) (m : ℕ) (p δ : ℝ) : ℝ :=
  2*((width m:ℝ)^3*((δ+(8/((width m:ℝ)*R.val))^p)*9))

include a in
theorem wide_norm [FiniteDimensional ℝ (low Q Δ p)] (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) (hp : 0 ≤ p)
    (hv : v ∈ fixedEigen s ho 0) (hv₁ : ⟪v,v⟫ = 1) {R : Spacing} (hR : R.val ≤ 1)
    (hmR : 8 ≤ (width m:ℝ)*R.val) {f f' : low Q Δ p →L[ℝ] space Q Δ}
    (hff : ∀ x, flow G Δ R.val (f' x) = f x)
    {g : space Q Δ →L[ℝ] low Q Δ p} (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ δ) (hc : ‖g.comp f-1‖ ≤ 1/2) {z : space Q Δ}
    (hz : z ∈ fixed s ho) (hz₀ : ⟪v,z⟫ = 0) :
    ‖evenHop s h ho hm (z-evenColumn s ho v f' (coefficientMap f' (wideRow R g) z))‖ ≤
      wideRate R m p δ*‖z‖ := by
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have hR₀ : 0 < R.val := R.property
  have ht : UnitRadius (8/(width m:ℝ)) := ⟨by positivity,(div_le_one hw₀).mpr (by exact_mod_cast hm)⟩
  have hRu : UnitRadius R.val := ⟨hR₀,hR⟩
  let u := 8/((width m:ℝ)*R.val)
  have hu : UnitRadius u := ⟨by positivity,(div_le_one (by positivity)).mpr hmR⟩
  have hprod : 8/(width m:ℝ) = u*R.val := by unfold u; field_simp
  let c := coefficientMap f' (wideRow R g) z
  let y := flow G Δ R.val z
  let D := Renew.remainder f g (g.comp f)⁻¹ʳ
  have hD : D y = y-f c := by
    have h₁ : D y = y-f (coefficientMap f g y) := rfl
    rw [h₁,← wide_coefficient hff z]
  let w := average s ho (z-f' c)
  have hvn : ‖v‖ = 1 := by
    have h₁ := real_inner_self_eq_norm_sq v
    rw [hv₁] at h₁
    nlinarith only [h₁,norm_nonneg v]
  have hw : w = z-average s ho (f' c) := by
    unfold w
    rw [map_sub,average_fixed s ho hz]
  have he : z-evenColumn s ho v f' c = w-⟪v,w⟫ • v := by
    rw [evenColumn_apply,hw,inner_sub_right,hz₀,zero_sub,neg_smul]
    abel
  let t := (width m:ℝ)^3*((δ+u^p)*9)
  have hu₀ : 0 ≤ u^p := Real.rpow_nonneg hu.1.le _
  have h₁ : ‖evenHop s h ho hm w‖ ≤ t*‖z‖ := by
    refine (evenHop_norm s h ho hm w).trans ?_
    unfold t
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₂ : flow G Δ (8/(width m:ℝ)) (z-f' c) = flow G Δ u (D y) := by
      rw [hprod,← flow_mul s.geometry.conformal s.geometry.bounded hu hRu,map_sub (flow G Δ R.val),
        hff,hD]
    have h₃ := one_step s hp hu hf hg hd hc
    have h₄ : ‖flow G Δ u (D y)‖ ≤ (δ+u^p)*9*‖y‖ :=
      ((step Q Δ u*D).le_opNorm y).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg y))
    have h₅ : ‖y‖ ≤ ‖z‖ := flow_contract s.geometry.conformal s.geometry.bounded hRu z
    rw [← average_flow s ho ht]
    refine (average_norm s ho _).trans ?_
    unfold w
    rw [← average_flow s ho ht,h₂]
    exact (average_norm s ho _).trans (h₄.trans (mul_le_mul_of_nonneg_left h₅ (by positivity)))
  have h₂ : (width m:ℝ)^3*|⟪v,w⟫| ≤ t*‖z‖ := by
    have h₃ := evenHop_read s h ho a hΔ hm (d := 0) (by norm_num) hv w
    have h₄ := abs_real_inner_le_norm v (evenHop s h ho hm w)
    rw [h₃,hvn,one_mul,abs_mul,sub_zero,show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast,
      abs_of_pos (by positivity)] at h₄
    exact h₄.trans h₁
  have h₃ : ‖evenHop s h ho hm v‖ ≤ (width m:ℝ)^3 := by
    refine (evenHop_norm s h ho hm v).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (flow_contract s.geometry.conformal s.geometry.bounded ht _).trans
      ((average_norm s ho v).trans_eq hvn)
  rw [he,map_sub,map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ⟪v,w⟫)
  change _ ≤ 2*t*‖z‖
  linarith only [h₁,h₂,h₄]

include a in
/-- The states in units of the wall decay geometrically. -/
theorem wide_states [FiniteDimensional ℝ (low Q Δ p)] (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) (hp : 0 ≤ p)
    (hv : v ∈ fixedEigen s ho 0) (hv₁ : ⟪v,v⟫ = 1) {R : Spacing} (hR : R.val ≤ 1)
    (hmR : 8 ≤ (width m:ℝ)*R.val) {f f' : low Q Δ p →L[ℝ] space Q Δ}
    (hff : ∀ x, flow G Δ R.val (f' x) = f x)
    {g : space Q Δ →L[ℝ] low Q Δ p} (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ δ) (hc : ‖g.comp f-1‖ ≤ 1/2) (l : ℕ) :
    (∀ x, states s h ho hm v f' (wideRow R g) l x ∈ fixed s ho ∧
      ⟪v,states s h ho hm v f' (wideRow R g) l x⟫ = 0) ∧
    ‖states s h ho hm v f' (wideRow R g) l‖ ≤
      ‖states s h ho hm v f' (wideRow R g) 0‖*wideRate R m p δ^l := by
  have hr : 0 ≤ wideRate R m p δ := by
    have := R.property
    unfold wideRate
    positivity
  induction l with
  | zero =>
    refine ⟨fun x => ?_,by rw [pow_zero,mul_one]⟩
    rw [states_zero]
    exact ⟨evenHop_mem s h ho hm _,evenHop_center s h ho a hΔ hm hv (evenColumn_center s ho hv₁ f' x)⟩
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih
    refine ⟨fun x => ?_,?_⟩
    · rw [states_succ]
      refine ⟨evenHop_mem s h ho hm _,evenHop_center s h ho a hΔ hm hv ?_⟩
      rw [inner_sub_right,(h₁ x).2,evenColumn_center s ho hv₁,sub_self]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [states_succ]
      refine (wide_norm s h ho a hΔ hm hp hv hv₁ hR hmR hff hf hg hδ hd hc (h₁ x).1 (h₁ x).2).trans ?_
      have h₃ := (states s h ho hm v f' (wideRow R g) l).le_opNorm x
      calc
        _ ≤ wideRate R m p δ*(‖states s h ho hm v f' (wideRow R g) 0‖*wideRate R m p δ^l*‖x‖) :=
          mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg x))) hr
        _ = _ := by rw [pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
