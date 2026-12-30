module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Fixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recursion of the fixed law. At every step the symmetric centered
part of the elimination templates is removed and the block sum is
applied. The state decays, and slow solutions are constant. -/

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
open Stress.Insertion.Radial (Band Eigen Lowest UnitRadius flow flow_contract)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology RealInnerProductSpace Ring

section Abstract

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →L[ℝ] H) (f : E →L[ℝ] H) (R : H →L[ℝ] E)

/-- The step `T` after the removal of the columns `f` with coefficients `R`. -/
def reduce : ℕ → E →L[ℝ] H
  | 0 => T.comp f
  | l+1 => T.comp (reduce l-f.comp (R.comp (reduce l)))

theorem reduce_zero (x : E) : reduce T f R 0 x = T (f x) := rfl

theorem reduce_succ (l : ℕ) (x : E) :
    reduce T f R (l+1) x = T (reduce T f R l x-f (R (reduce T f R l x))) := rfl

/-- Slow solutions of the reduced recursion are constant. -/
theorem reduce_rigid [CompleteSpace H] {t C γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (hγt : t*Real.exp γ < 1)
    (hX : ∀ l, ‖reduce T f R l‖ ≤ C*t^l) (hT : Still T γ) :
    Rigid (fun l => R.comp (reduce T f R l)) γ := by
  have hc : γ < -Real.log t := by
    have h₁ := Real.log_lt_log (mul_pos ht (Real.exp_pos γ)) hγt
    rw [Real.log_one,Real.log_mul ht.ne' (Real.exp_pos γ).ne',Real.log_exp] at h₁
    linarith only [h₁]
  refine Rigid.of_state hγ hc hT (X := reduce T f R) (C := C) (fun l => (hX l).trans_eq ?_)
    (fun _ => rfl) rfl fun _ => rfl
  rw [show -(-Real.log t*(l:ℝ)) = l*Real.log t by ring,Real.exp_natCast_mul,Real.exp_log ht]

end Abstract

variable {Q : FieldLaw 2} {Δ p : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) {m : ℕ}
local notation "G" => magneticExtension (normalizedKernel Q)

/-- The symmetric centered part of the templates. -/
def evenColumn (v : space Q Δ) (f : low Q Δ p →L[ℝ] space Q Δ) : low Q Δ p →L[ℝ] space Q Δ :=
  (average s ho).comp f-((innerSL ℝ v).comp ((average s ho).comp f)).smulRight v

theorem evenColumn_apply (v : space Q Δ) (f : low Q Δ p →L[ℝ] space Q Δ) (x : low Q Δ p) :
    evenColumn s ho v f x = average s ho (f x)-⟪v,average s ho (f x)⟫ • v := by
  unfold evenColumn
  rw [_root_.sub_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]

/-- The coefficient of a state. -/
def coefficientMap [FiniteDimensional ℝ (low Q Δ p)] (f : low Q Δ p →L[ℝ] space Q Δ)
    (g : space Q Δ →L[ℝ] low Q Δ p) : space Q Δ →L[ℝ] low Q Δ p := ((g.comp f)⁻¹ʳ).comp g

/-- The states of the recursion. -/
def states [FiniteDimensional ℝ (low Q Δ p)] (hm : 8 ≤ width m) (v : space Q Δ)
    (f : low Q Δ p →L[ℝ] space Q Δ) (g : space Q Δ →L[ℝ] low Q Δ p) :
    ℕ → low Q Δ p →L[ℝ] space Q Δ :=
  reduce (evenHop s h ho hm) (evenColumn s ho v f) (coefficientMap f g)

theorem states_zero [FiniteDimensional ℝ (low Q Δ p)] (hm : 8 ≤ width m) (v : space Q Δ)
    (f : low Q Δ p →L[ℝ] space Q Δ) (g : space Q Δ →L[ℝ] low Q Δ p) (x : low Q Δ p) :
    states s h ho hm v f g 0 x = evenHop s h ho hm (evenColumn s ho v f x) := by
  unfold states
  rw [reduce_zero]

theorem states_succ [FiniteDimensional ℝ (low Q Δ p)] (hm : 8 ≤ width m) (v : space Q Δ)
    (f : low Q Δ p →L[ℝ] space Q Δ) (g : space Q Δ →L[ℝ] low Q Δ p) (l : ℕ) (x : low Q Δ p) :
    states s h ho hm v f g (l+1) x = evenHop s h ho hm (states s h ho hm v f g l x-
      evenColumn s ho v f (coefficientMap f g (states s h ho hm v f g l x))) := by
  unfold states
  rw [reduce_succ]

variable {ν : Collision.State} (a : Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Sample ν
    (normalizedKernel Q)) {v : space Q Δ}

theorem evenHop_mem (hm : 8 ≤ width m) (z : space Q Δ) : evenHop s h ho hm z ∈ fixed s ho := by
  rw [evenHop_apply]
  exact average_mem s ho _

include a in
/-- Centered states stay centered. -/
theorem evenHop_center (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) (hv : v ∈ fixedEigen s ho 0) {z : space Q Δ}
    (hz : ⟪v,z⟫ = 0) : ⟪v,evenHop s h ho hm z⟫ = 0 := by
  rw [evenHop_read s h ho a hΔ hm (by norm_num) hv,hz,mul_zero]

theorem evenColumn_center (hv : ⟪v,v⟫ = 1) (f : low Q Δ p →L[ℝ] space Q Δ) (x : low Q Δ p) :
    ⟪v,evenColumn s ho v f x⟫ = 0 := by
  rw [evenColumn_apply,inner_sub_right,real_inner_smul_right,hv,mul_one,sub_self]

theorem evenColumn_mem (hv : v ∈ fixed s ho) (f : low Q Δ p →L[ℝ] space Q Δ) (x : low Q Δ p) :
    evenColumn s ho v f x ∈ fixed s ho := by
  rw [evenColumn_apply]
  exact (fixed s ho).sub_mem (average_mem s ho _) ((fixed s ho).smul_mem _ hv)

/-- The rate of one step after the removal. -/
def stepRate (m : ℕ) (p δ : ℝ) : ℝ := 2*((width m:ℝ)^3*((δ+(8/(width m:ℝ))^p)*9))

include a in
/-- One step contracts every symmetric centered state. -/
theorem removed_norm [FiniteDimensional ℝ (low Q Δ p)] (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) (hp : 0 ≤ p)
    (hv : v ∈ fixedEigen s ho 0) (hv₁ : ⟪v,v⟫ = 1) {f : low Q Δ p →L[ℝ] space Q Δ}
    {g : space Q Δ →L[ℝ] low Q Δ p} (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) {δ : ℝ}
    (hd : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ δ) (hc : ‖g.comp f-1‖ ≤ 1/2) {z : space Q Δ}
    (hz : z ∈ fixed s ho) (hz₀ : ⟪v,z⟫ = 0) :
    ‖evenHop s h ho hm (z-evenColumn s ho v f (coefficientMap f g z))‖ ≤ stepRate m p δ*‖z‖ := by
  have hw₀ : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have ht : UnitRadius (8/(width m:ℝ)) := ⟨by positivity,(div_le_one hw₀).mpr (by exact_mod_cast hm)⟩
  let D := Renew.remainder f g (g.comp f)⁻¹ʳ
  let w := average s ho (D z)
  have hD : D z = z-f (coefficientMap f g z) := rfl
  have hvn : ‖v‖ = 1 := by
    have h₁ := real_inner_self_eq_norm_sq v
    rw [hv₁] at h₁
    nlinarith only [h₁,norm_nonneg v]
  have hw : w = z-average s ho (f (coefficientMap f g z)) := by
    unfold w
    rw [hD,map_sub,average_fixed s ho hz]
  have he : z-evenColumn s ho v f (coefficientMap f g z) = w-⟪v,w⟫ • v := by
    rw [evenColumn_apply,hw,inner_sub_right,hz₀,zero_sub,neg_smul]
    abel
  let t := (width m:ℝ)^3*((δ+(8/(width m:ℝ))^p)*9)
  have hmain (y : space Q Δ) (hy : ‖flow G Δ (8/(width m:ℝ)) y‖ ≤ (δ+(8/(width m:ℝ))^p)*9*‖z‖) :
      ‖evenHop s h ho hm y‖ ≤ t*‖z‖ := by
    refine (evenHop_norm s h ho hm y).trans ?_
    rw [← average_flow s ho ht]
    unfold t
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((average_norm s ho _).trans hy) (by positivity)
  have h₁ : ‖evenHop s h ho hm w‖ ≤ t*‖z‖ := by
    refine hmain w ?_
    have h₂ := one_step s hp ht hf hg hd hc
    have h₃ : ‖flow G Δ (8/(width m:ℝ)) (D z)‖ ≤ (δ+(8/(width m:ℝ))^p)*9*‖z‖ :=
      ((step Q Δ (8/(width m:ℝ))*D).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg z))
    unfold w
    rw [← average_flow s ho ht]
    exact (average_norm s ho _).trans h₃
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
/-- All states decay geometrically. -/
theorem states_norm [FiniteDimensional ℝ (low Q Δ p)] (hΔ : 1/2 < Δ) (hm : 8 ≤ width m) (hp : 0 ≤ p)
    (hv : v ∈ fixedEigen s ho 0) (hv₁ : ⟪v,v⟫ = 1) {f : low Q Δ p →L[ℝ] space Q Δ}
    {g : space Q Δ →L[ℝ] low Q Δ p} (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ‖g-(low Q Δ p).orthogonalProjectionOnto‖ ≤ δ) (hc : ‖g.comp f-1‖ ≤ 1/2) (l : ℕ) :
    (∀ x, states s h ho hm v f g l x ∈ fixed s ho ∧ ⟪v,states s h ho hm v f g l x⟫ = 0) ∧
      ‖states s h ho hm v f g l‖ ≤ ‖states s h ho hm v f g 0‖*stepRate m p δ^l := by
  have hr : 0 ≤ stepRate m p δ := by unfold stepRate; positivity
  induction l with
  | zero =>
    refine ⟨fun x => ?_,by rw [pow_zero,mul_one]⟩
    rw [states_zero]
    refine ⟨evenHop_mem s h ho hm _,?_⟩
    exact evenHop_center s h ho a hΔ hm hv (evenColumn_center s ho hv₁ f x)
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := ih
    refine ⟨fun x => ?_,?_⟩
    · rw [states_succ]
      refine ⟨evenHop_mem s h ho hm _,evenHop_center s h ho a hΔ hm hv ?_⟩
      rw [inner_sub_right,(h₁ x).2,evenColumn_center s ho hv₁,sub_self]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      rw [states_succ]
      refine (removed_norm s h ho a hΔ hm hp hv hv₁ hf hg hd hc (h₁ x).1 (h₁ x).2).trans ?_
      have h₃ := (states s h ho hm v f g l).le_opNorm x
      calc
        _ ≤ stepRate m p δ*(‖states s h ho hm v f g 0‖*stepRate m p δ^l*‖x‖) :=
          mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg x))) hr
        _ = _ := by rw [pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
