module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A monotone family of record spaces has strongly continuous
projections off a countable set of parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter Set Submodule TopologicalSpace
open UniqueCFT.Entropy.Kosaki (projection_dist_le)
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : ℝ → Submodule ℝ E} [∀ t, (P t).HasOrthogonalProjection]

theorem ordered_dist {A B : Submodule ℝ E}
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (h : A ≤ B) (x : E) :
    dist (A.starProjection x) (B.starProjection x) ^ 2 =
      ‖B.starProjection x‖ ^ 2 - ‖A.starProjection x‖ ^ 2 := by
  have he : A.starProjection (B.starProjection x) = A.starProjection x :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x
  have hz := starProjection_inner_eq_zero (B.starProjection x) _ (A.starProjection_apply_mem x)
  rw [he] at hz
  rw [dist_comm,dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_right,hz,sub_zero,
    inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm]
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hz
  rw [hz]

theorem monotone_energy (h : Monotone P) (x : E) :
    Monotone (fun t => ‖(P t).starProjection x‖ ^ 2) := by
  intro s t hst
  exact sub_nonneg.mp ((sq_nonneg _).trans_eq (ordered_dist (h hst) x))

theorem moving_dist (h : Monotone P) (s t : ℝ) (x : E) :
    dist ((P s).starProjection x) ((P t).starProjection x) ^ 2 =
      |‖(P s).starProjection x‖ ^ 2 - ‖(P t).starProjection x‖ ^ 2| := by
  rcases le_total s t with hst|hts
  · rw [ordered_dist (h hst),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (monotone_energy h x hst))]
  rw [dist_comm,ordered_dist (h hts),abs_of_nonneg (sub_nonneg.mpr (monotone_energy h x hts))]

theorem continuous_reading (h : Monotone P) {x : E} {t : ℝ}
    (hc : ContinuousAt (fun s => ‖(P s).starProjection x‖ ^ 2) t) :
    ContinuousAt (fun s => (P s).starProjection x) t := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := ((hc.tendsto.sub (tendsto_const_nhds
    (x := ‖(P t).starProjection x‖ ^ 2))).abs).sqrt
  simp only [sub_self,abs_zero,Real.sqrt_zero] at ht
  exact ht.congr fun s => by rw [← moving_dist h,Real.sqrt_sq dist_nonneg]

theorem continuous_all (h : Monotone P) {x : ℕ → E} (hd : DenseRange x)
    {t : ℝ} (hc : ∀ i, ContinuousAt (fun s => ‖(P s).starProjection (x i)‖ ^ 2) t)
    (y : E) : ContinuousAt (fun s => (P s).starProjection y) t := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd y (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (continuous_reading h (hc i)) (ε / 3)
    (by positivity)] with s hs
  refine (dist_triangle4 _ ((P s).starProjection (x i)) ((P t).starProjection (x i)) _).trans_lt ?_
  have h₁ := projection_dist_le (P s) y (x i)
  have h₂ := projection_dist_le (P t) (x i) y
  rw [dist_comm (x i) y] at h₂
  linarith only [hs,hi,h₁,h₂]

theorem jumps [SeparableSpace E] (h : Monotone P) :
    ∃ B : Set ℝ, B.Countable ∧
      ∀ t ∉ B, ∀ x : E, ContinuousAt (fun s => (P s).starProjection x) t := by
  obtain ⟨x,hx⟩ := exists_dense_seq E
  refine ⟨_,Set.countable_iUnion (fun i =>
    (monotone_energy h (x i)).countable_not_continuousAt),?_⟩
  intro t ht
  exact continuous_all h hx fun i => by
    by_contra hi
    exact ht (Set.mem_iUnion.mpr ⟨i,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
