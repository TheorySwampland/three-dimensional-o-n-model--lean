module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! # Comparing transported moments with and without the collision cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

open Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

open Approximation
open scoped Classical

namespace Transport

theorem integral_near {F : Site → Site} {u : Site → ℝ} (hA : 1 ≤ A)
    (hε : 0 < ε) (P : Monomial r) (hp : P.Bound ν d C)
    (hrow : SmallRows ν (max 18 A) r P.color ((C*A) / Report.unit ν r) δ ε)
    (hf : Set.InjOn F (shell r : Set Site))
    (hi : ∀ x ∈ shell r, F x ∈ box (max 18 A * r))
    (hu : ∀ x ∈ shell r, |u x| ≤ A)
    (hl : ∀ x ∈ shell r, ∀ y ∈ shell r, dist (F x) (F y) ≤ A * dist x y) :
    |∫ σ, P.mapOn F u (Finset.univ.filter fun x => ¬Spaced (δ/A) x) σ ∂ν.toMeasure| ≤ ε := by
  let Y := Finset.univ.filter (fun x : Fin P.degree → ↥(shell r) => ¬Spaced (δ/A) x)
  let v (x : Fin P.degree → ↥(shell r)) i := F (x i).val
  have hv : Function.Injective v := by
    intro x y h
    exact funext fun i => Subtype.ext (hf (x i).property (y i).property (congrFun h i))
  have hb := IsBoundedObservable.of_continuous (P.continuous_mapOn F u Y)
  apply le_of_sq_le_sq _ hε.le
  rw [sq_abs]
  refine (Mesh.Grid.sq_average_le (hb.integrable ν) ((Mesh.Grid.bounded_sq hb).integrable ν)).trans ?_
  suffices he : (∫ σ, |P.mapOn F u Y σ|^2 ∂ν.toMeasure) ≤ ε^2 by
    simpa only [sq_abs] using he
  refine hrow.image v hv Y (fun x => (∏ j, P.weight j (x j).val) * ∏ j, u (x j).val)
    (fun x _ i => hi _ (x i).property) ?_ ?_
  · intro x _
    have hW := weights_le P hp x
    have hw : |∏ j, u (x j).val| ≤ (A:ℝ)^P.degree := by
      rw [Finset.abs_prod, ← Fin.prod_const P.degree]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hu _ (x i).property
    rw [abs_mul, mul_div_right_comm, mul_pow]
    exact mul_le_mul hW hw (abs_nonneg _) ((abs_nonneg _).trans hW)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold Spaced at h
    push Not at h
    obtain ⟨i,j,hij,hij'⟩ := h
    have ha : 0 < (A:ℝ) := Nat.cast_pos.mpr hA
    refine ⟨i,j,hij,(hl _ (x i).property _ (x j).property).trans_lt ?_⟩
    exact (mul_lt_mul_of_pos_left hij' ha).trans_eq (by field_simp)

theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ P : Monomial (n k), P.Bound ν d C →
      let Y := Finset.univ.filter (fun x : Fin P.degree → ↥(shell (n k)) => ¬Spaced δ x)
      |∫ σ, P.mapOn (f k) (w k) Y σ ∂ν.toMeasure| ≤ ε ∧
      |∫ σ, P.mapOn id 1 Y σ ∂ν.toMeasure| ≤ ε := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast t.pos
  have ha' : 0 < (A:ℝ) := zero_lt_one.trans_le ha
  obtain ⟨δ,hδ,hr⟩ := collision_bound hν hS h (max 18 A) d (mul_pos hC ha') hε
  refine ⟨δ/A, div_pos hδ ha', ?_⟩
  filter_upwards [hn.eventually hr, t.injective, t.inside, t.bound, t.lipschitz]
    with k hk hf hi hw hl P hp Y
  have hs : SmallRows ν (max 18 A) (n k) P.color ((C*A) / Report.unit ν (n k)) δ ε :=
    hk P.degree hp.degree P.color
  constructor
  · exact integral_near t.pos hε P hp hs hf (fun x hx =>
      Cut.box_subset (Nat.mul_le_mul_right _ (le_max_right _ _)) (hi x hx)) hw hl
  · refine integral_near t.pos hε P hp hs (Set.injOn_id _) ?_ ?_ ?_
    · exact fun _ hx => Cut.box_subset (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Finset.sdiff_subset hx)
    · intro x _
      simpa only [Pi.one_apply, abs_one] using ha
    · exact fun x _ y _ => le_mul_of_one_le_left dist_nonneg ha

theorem separated_all (t : Transport ν z n f w A) (d : ℕ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m ≤ d, ∀ l : Fin m → Fin 2,
      ∀ x : Fin m → ↥(shell (n k)), Spaced δ x →
      (z (mesh (n k))).val ^ m *
        |(∏ i, w k (x i).val) * spinMoment ν l (fun i => f k (x i).val) -
          spinMoment ν l (fun i => (x i).val)| ≤ ε :=
  (eventually_all_finite (Set.finite_Iic d)).mpr fun m _ =>
    eventually_all.mpr fun l => t.separated m l δ hδ ε hε

theorem far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : Monomial (n k), P.Bound ν d C →
      let Y := Finset.univ.filter (Spaced (r := n k) (k := P.degree) δ)
      |(∫ σ, P.mapOn (f k) (w k) Y σ ∂ν.toMeasure) -
        (∫ σ, P.mapOn id 1 Y σ ∂ν.toMeasure)| ≤ ε := by
  obtain ⟨L,hL,hu⟩ := unit_comparison hν hS h
  have hm := mass_pos hC hL d
  have he := div_pos hε hm
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hn.eventually hu,
    t.separated_all d hδ he] with k hk hl ht P hp Y
  rw [P.mapOn_id, P.integral_mapOn, P.integral_sumOn, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  let b := fun x : Fin P.degree → ↥(shell (n k)) =>
    (∏ i, w k (x i).val) * spinMoment ν P.color (fun i => f k (x i).val) -
      spinMoment ν P.color (fun i => (x i).val)
  exact (total_error hk hC hL he hl P hp Y b
    (fun x hx => ht _ hp.degree P.color x (Finset.mem_filter.mp hx).2)).trans_eq
      (mul_div_cancel₀ _ hm.ne')

end Transport

private theorem add_tail {a b x y : ℝ}
    (h : |a-b| ≤ ε/3) (hx : |x| ≤ ε/3) (hy : |y| ≤ ε/3) :
    |a + x - (b + y)| ≤ ε := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans
    ((add_le_add h ((abs_sub _ _).trans (add_le_add hx hy))).trans_eq (by ring))

theorem map_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (t : Transport ν z n f w A) (d : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ P : Monomial (n k), P.Bound ν d C →
      |(∫ σ, P.mapEval (f k) (w k) σ ∂ν.toMeasure) - (∫ σ, P.eval σ ∂ν.toMeasure)| ≤ ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,ht⟩ := Transport.near hν hS h hn t d hC he
  filter_upwards [ht, Transport.far hν hS h hn t d hC hδ he] with k hk hf P hp
  rw [← P.mapEval_id, P.split_mapOn (f k) (w k) ν (Spaced δ),
    P.split_mapOn id 1 ν (Spaced δ)]
  exact add_tail (hf P hp) (hk P hp).1 (hk P hp).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
