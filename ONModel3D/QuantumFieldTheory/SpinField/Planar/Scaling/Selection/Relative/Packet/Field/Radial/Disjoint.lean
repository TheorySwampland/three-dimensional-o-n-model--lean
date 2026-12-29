module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross

/-! Radial bounds for the pairing of observables supported in disjoint balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
    {x y : Point 2} {r R : Spacing}

open Stress.Shear.Net.Packet in
/-- Inversion of an exterior observable preserves its radial image. -/
theorem reflect_inside (x : Point 2) (r : Spacing) (F : exterior s x r) :
    ∃ P : interior Q x r, inward s x r P = outward s x r F ∧ ‖P‖ ≤ ‖F‖ := by
  let f := reflected s.regular.products Δ x r
  let g := placed s.regular.products Δ x r
  have ht : interior Q x r = (Submodule.span ℝ (Set.range g)).topologicalClosure :=
    Window.placed_total s.regular s.moments Δ x r
  let : CompleteSpace (interior Q x r) := by
    rw [ht]
    exact isClosed_closure.completeSpace_coe
  let V : Atom → interior Q x r := fun i => ⟨g i, by
    rw [ht]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩
  have hs : exterior s x r = (Submodule.span ℝ (Set.range f)).topologicalClosure := rfl
  have hi (i j : Atom) : ⟪f i,f j⟫ = ⟪f i,f j⟫ := rfl
  have hc (i j : Atom) : ⟪V i,V j⟫ = ⟪f i,f j⟫ :=
    (Window.reflected_isometry s.regular.products s.normalized x r i j).symm
  refine ⟨linear hs V F,?_,linear_norm hs hi hc F⟩
  refine (inclusion_dense hs).induction_on (p := fun u =>
    inward s x r (linear hs V u) = outward s x r u) F
    (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  rw [linear_apply hs hi hc]
  change _ = linear hs (fun i : Atom => radial (normalizedKernel Q) Δ i.val) (inclusion hs p)
  rw [linear_apply hs (fun i j => (Window.reflected_isometry s.regular.products
    s.normalized x r i j).symm) (cross_reverse s x r)]
  have hV (a : Atom) := inward_single s x r (V a) a rfl
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hV]

private theorem separated (h : r.val + R.val < Critical.Interaction.radius (x - y)) :
    interior Q x r ≤ exterior s y R := by
  unfold interior
  rw [Current.Lattice.Unique.regionSpace_ball s.regular.products s.regular s.moments]
  refine Current.Lattice.Unique.regionSpace_le_outer _ _ _ _ fun z hz => ?_
  have ht : Critical.Interaction.radius (x - y) ≤
      Critical.Interaction.radius (z - x) + Critical.Interaction.radius (z - y) :=
    Current.Lattice.Unique.radius_triangle x y z
  change Critical.Interaction.radius (z - x) < r.val at hz
  linarith only [ht,h,hz]

private theorem reverse_gap (h : r.val + R.val < Critical.Interaction.radius (x - y)) :
    R.val + r.val < Critical.Interaction.radius (y - x) := by
  rw [add_comm, ← neg_sub x y,Geometry.interaction_radius,Geometry.radius_neg]
  exact h

private def across (h : r.val + R.val < Critical.Interaction.radius (x - y))
    (P : interior Q x r) : exterior s y R := ⟨P.val, separated s h P.property⟩

/-- A loss by a fixed factor across one sphere would be repeated at
every successive inversion, while the ambient norm never increases. -/
private theorem iterate_bound {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (h : r.val + R.val < Critical.Interaction.radius (x - y)) (P : interior Q x r)
    (hp : ‖inward s x r P‖ ≤ c * ‖outward s y R (across s h P)‖) :
    ‖outward s y R (across s h P)‖ ≤ c^n * ‖P‖ := by
  induction n generalizing x y r R with
  | zero =>
    rw [pow_zero,one_mul]
    exact outward_norm s y R _
  | succ n ih =>
    obtain ⟨G,he,hg⟩ := reflect_inside s y R (across s h P)
    have hr := reverse_gap h
    have hsq : ‖outward s y R (across s h P)‖ ^ 2 ≤
        ‖inward s x r P‖ * ‖outward s x r (across s hr G)‖ := by
      rw [← real_inner_self_eq_norm_sq]
      have ht := pairing s y R G (across s h P)
      rw [he] at ht
      rw [← ht,real_inner_comm]
      exact (pairing s x r P (across s hr G)).le.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (outward s y R (across s h P))).eq_or_lt with hb|hb
    · rw [← hb]
      positivity
    have hstep : ‖outward s y R (across s h P)‖ ≤ c * ‖outward s x r (across s hr G)‖ := by
      apply le_of_mul_le_mul_left _ hb
      rw [← sq,← mul_assoc,mul_comm _ c]
      exact hsq.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hn := ih hr G ((congrArg norm he).le.trans hstep)
    refine hstep.trans ((mul_le_mul_of_nonneg_left hn hc).trans ?_)
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg hc (pow_nonneg hc _))

private theorem compare_norm (h : r.val + R.val < Critical.Interaction.radius (x - y))
    (P : interior Q x r) : ‖outward s y R (across s h P)‖ ≤ ‖inward s x r P‖ := by
  by_contra! he
  have hb := (norm_nonneg _).trans_lt he
  let c := ‖inward s x r P‖ / ‖outward s y R (across s h P)‖
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hb.le
  have hl : c < 1 := (div_lt_one hb).mpr he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hl).mul_const ‖P‖
  rw [zero_mul] at ht
  exact hb.not_ge (ge_of_tendsto ht (Filter.Eventually.of_forall fun n =>
    iterate_bound s hc n h P (div_mul_cancel₀ _ hb.ne').symm.le))

theorem disjoint (h : r.val + R.val < Critical.Interaction.radius (x - y))
    (f : interior Q x r) (g : interior Q y R) :
    |⟪f.val,g.val⟫| ≤ ‖inward s x r f‖ * ‖inward s y R g‖ := by
  rw [real_inner_comm,mul_comm]
  change |⟪g.val,(across s h f).val⟫| ≤ _
  rw [pairing]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (compare_norm s h f) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
