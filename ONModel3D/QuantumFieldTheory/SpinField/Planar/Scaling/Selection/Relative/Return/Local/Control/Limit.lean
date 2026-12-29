module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Absolute
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Packet

variable {x : ℕ → regular hk} {T : Module.End ℝ (regular hk)}

private theorem exists_linear (hx : Absolute x)
    (h : Bound (fun y : regular hk => ‖(T y).val‖)) :
    ∃ g : Scalars →L[ℝ] Hilbert q, ∀ c, g c = (T (combine hx c)).val := by
  obtain ⟨k,p,hp,C,hC,ht⟩ := h
  let L := ((regular hk).subtype.comp T).comp (combine hx)
  have hb (c : Scalars) :
      ‖L c‖ ≤ (C * ∑' n, size hk k p (x n).val) * ‖c‖ := by
    rw [mul_assoc]
    exact (ht _).trans (mul_le_mul_of_nonneg_left (combine_le hx k p hp c) hC)
  exact ⟨L.mkContinuous _ hb,fun _ => rfl⟩

/-- Test the pointwise limit of finite predictions on bounded scalar
combinations of an absolutely summable family of regular inputs. -/
theorem limit_continuous {U : ℕ → Module.End ℝ (regular hk)}
    (hU : ∀ n, Bound (fun y : regular hk => ‖(U n y).val‖))
    (ht : ∀ y, Tendsto (fun n => (U n y).val) atTop (𝓝 (T y).val))
    (hx : Absolute x) : Continuous (fun c => (T (combine hx c)).val) := by
  choose g hg using fun n => exists_linear hx (hU n)
  have hh (c : Scalars) : Tendsto (fun n => g n c) atTop (𝓝 (T (combine hx c)).val) := by
    simpa only [hg] using ht (combine hx c)
  obtain ⟨C,hC⟩ := banach_steinhaus (g := g) (fun c => by
    obtain ⟨B,hB⟩ := (hh c).norm.bddAbove_range
    exact ⟨B,fun n => hB (Set.mem_range_self n)⟩)
  let L := ((regular hk).subtype.comp T).comp (combine hx)
  have h (c : Scalars) : ‖L c‖ ≤ C * ‖c‖ :=
    le_of_tendsto' (hh c).norm fun n => (g n).le_of_opNorm_le (hC n) c
  exact (L.mkContinuous _ h).continuous

/-- The finite sums of layer prices are continuous on the full
Hilbert space. Their joint sublevel sets remain closed under the
pointwise limit, without any continuity assumption on the limit
with respect to the regular norms. -/
theorem uniform_size (hx : Absolute x) (hc : Continuous (fun c => (T (combine hx c)).val))
    (k p : ℕ) (hp : 2 ≤ p) : ∃ C : ℝ, ∀ n, size hk k p (T (x n)).val ≤ C := by
  let Y := T.comp (combine hx)
  let S (B : ℕ) := {c : Scalars | size hk k p (Y c).val ≤ B}
  have hcl (B : ℕ) : IsClosed (S B) := by
    have he : S B = ⋂ J : ℕ, {c | ∑ j ∈ range J, price hk k p (Y c).val j ≤ B} := by
      ext c
      simp only [S,Set.mem_iInter,Set.mem_ofPred_eq]
      have h := total hk k p hp (Y c)
      exact ⟨fun hu J => (h.summable.sum_le_tsum (range J)
        (fun _ _ => price_nonneg ..)).trans hu,fun h' => le_of_tendsto' h.tendsto_sum_nat h'⟩
    rw [he]
    exact isClosed_iInter fun J => isClosed_le (continuous_finsetSum _ fun j _ =>
      (continuous_price hk j k p (by omega)).comp hc) continuous_const
  have hcov : (⋃ B, S B) = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    obtain ⟨B,hB⟩ := exists_nat_ge (size hk k p (Y c).val)
    exact Set.mem_iUnion.mpr ⟨B,hB⟩
  obtain ⟨B,u,hu⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let t := r/2
  have ht : 0 < t := half_pos hr
  refine ⟨((B:ℝ)+B)/t,fun n => ?_⟩
  have hmem : u + t • point n ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (point_norm n)).trans_lt (half_lt_self hr)
  have h₁ : size hk k p (Y (u + t • point n)).val ≤ B := hb hmem
  have h₂ : size hk k p (Y u).val ≤ B := interior_subset hu
  have h₃ := (size_sub k hp _ _).trans (add_le_add h₁ h₂)
  rw [map_add,map_smul,add_sub_cancel_left,size_smul,Real.norm_of_nonneg ht.le] at h₃
  rw [le_div_iff₀' ht]
  simpa only [Y,LinearMap.comp_apply,combine_point] using h₃

theorem of_limit {U : ℕ → Module.End ℝ (regular hk)}
    (hU : ∀ n, Bound (fun y : regular hk => ‖(U n y).val‖))
    (ht : ∀ y, Tendsto (fun n => (U n y).val) atTop (𝓝 (T y).val))
    (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun y => size hk k p (T y).val) := by
  refine of_absolute (fun c y => ?_) (fun _ hx =>
    uniform_size hx (limit_continuous hU ht hx) k p hp)
  rw [map_smul,size_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
