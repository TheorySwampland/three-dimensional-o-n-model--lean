module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Shrinking a magnetic configuration by a factor just below one
avoids the finitely many coincidences with the new center, even
when a point is sent exactly to zero at the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state flow flow_symm flow_state
  UnitRadius Band Eigen inner_vector_ext inv_radius inv_injective)
open Stress.Insertion.Radial.Compressed (act inverseShift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x : Config 2 n} {r R : Spacing}
    (s : Radial.System Q Δ) (j : Vertex.Joint Q) {v y : space Q Δ} {u : Point 2}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

private theorem good (hx : Good x) {a : ℝ} (ha : 0 < a) (hu : a + radius u ≤ 1)
    (hn : ∀ i, a • x i + u ≠ 0) : Good (fun i => a • x i + u) := by
  refine ⟨fun _ _ he => hx.1 (smul_right_injective _ ha.ne' (add_right_cancel he)),hn,?_⟩
  intro i
  have ht := Stress.Insertion.Wick.radius_comp (a • x i + u) u
  rw [add_sub_cancel_right,Stress.Geometry.radius_smul ha.le] at ht
  have hr := mul_lt_of_lt_one_right ha (hx.2.2 i)
  exact ht.trans_lt ((add_lt_add_left hr _).trans_le hu)

private theorem avoids {a : ℝ} (ha : 0 < a) (hx : Good x) (u : Point 2) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i, a • (t • x i) + u ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  by_cases he : a • ((1:ℝ) • x i) + u = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht h
    have h₁ := add_right_cancel (h.trans he.symm)
    exact (show t < 1 from ht).ne (smul_left_injective ℝ (hx.2.1 i)
      (smul_right_injective _ ha.ne' h₁))
  have hc : Continuous (fun t : ℝ => a • (t • x i) + u) := by fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 1).eventually_ne he)

theorem nudge (hu : r.val + radius u ≤ R.val) (hx : Good x) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), Good (t • x) ∧
      Good (fun i => (r.val/R.val) • (t • x) i + R.val⁻¹ • u) := by
  have ha := div_pos r.property R.property
  have hs : r.val/R.val + radius (R.val⁻¹ • u) ≤ 1 := by
    rw [Stress.Geometry.radius_smul (inv_pos.mpr R.property).le,
      inv_mul_eq_div,← add_div,div_le_one R.property]
    exact hu
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1),avoids ha hx (R.val⁻¹ • u)] with t ht hh
  exact ⟨hx.shrink ht.1 ht.2.le,good (hx.shrink ht.1 ht.2.le) ha hs hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
