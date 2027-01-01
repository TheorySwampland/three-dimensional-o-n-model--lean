module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A half-radius contraction of all magnetic words is still total.
These words can be observed after translating the center by up to
one enclosing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state flow flow_symm flow_state
  UnitRadius Band Eigen inner_vector_ext inv_radius inv_injective)
open Stress.Insertion.Radial.Compressed (act inverseShift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x : Config 2 n} {r R : Spacing}
    (s : Radial.System Q Δ) {v y : space Q Δ} {u : Point 2}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

def Small (x : Config 2 n) : Prop := ∀ k, radius (x k) < 1/2

include s in
theorem detect (h : ∀ n, ∀ l : Fin n → Fin 2, ∀ x : Config 2 n, Good x →
    Small x → ⟪v,state K₁ Δ l x⟫ = 0) : v = 0 := by
  have ht : UnitRadius (1/2:ℝ) := by constructor <;> norm_num
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have h₀ : flow K₁ Δ (1/2) v = 0 := by
    apply inner_vector_ext
    intro a
    have hu : Small ((1/2:ℝ) • a.point) := by
      intro i
      rw [Pi.smul_apply,Stress.Geometry.radius_smul ht.1.le]
      exact mul_lt_of_lt_one_right ht.1 (a.good.2.2 i)
    rw [inner_zero_left,flow_symm hc hb ht,vector_eq_state,flow_state hc hb ht _ a.good,
      real_inner_smul_right,h a.length a.label _ (a.good.shrink ht.1 ht.2) hu,mul_zero]
  apply Descendant.exhaust s
  intro p b hb'
  refine Descendant.on_band s ?_ hb'
  intro d _ z hz
  have he := flow_symm hc hb ht v z
  rw [h₀,inner_zero_left,hz _ ht,real_inner_smul_right] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Real.rpow_pos_of_pos ht.1 d).ne'

include s in
theorem ext (h : ∀ n, ∀ l : Fin n → Fin 2, ∀ x : Config 2 n, Good x →
    Small x → ⟪v,state K₁ Δ l x⟫ = ⟪y,state K₁ Δ l x⟫) : v = y := by
  apply sub_eq_zero.mp
  apply detect s
  intro n l x hx hs
  rw [inner_sub_left,h n l x hx hs,sub_self]

theorem remote (hx : Good x) (hs : Small x) (hu : radius u ≤ 1) :
    Good (fun k => inversion (inversion (x k) - u)) := by
  have he (k : Fin n) : 1 < radius (inversion (x k) - u) := by
    have hp := Stress.Geometry.radius_pos (hx.2.1 k)
    have hq : 2 < radius (inversion (x k)) := by
      rw [inv_radius (hx.2.1 k),← one_div,lt_div_iff₀ hp]
      linarith only [hs k]
    have ht := Stress.Insertion.Wick.radius_comp (inversion (x k)) u
    linarith only [hu,hq,ht]
  have hn (k : Fin n) : inversion (x k) - u ≠ 0 := by
    intro h₀
    have h := he k
    rw [h₀,show radius (0:Point 2) = 0 by simp [radius]] at h
    exact not_lt_of_ge zero_le_one h
  refine ⟨?_,?_,?_⟩
  · intro i j h
    exact hx.1 (Stress.Insertion.Radial.inv_injective
      (sub_left_inj.mp (Stress.Insertion.Radial.inv_injective h)))
  · exact fun k => Stress.Insertion.Radial.inv_ne (hn k)
  intro k
  rw [inv_radius (hn k)]
  exact inv_lt_one_of_one_lt₀ (he k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
