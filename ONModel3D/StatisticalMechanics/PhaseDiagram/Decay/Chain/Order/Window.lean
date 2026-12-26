module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Clip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Stair

/-! Bound the magnetic test by its mass times the reciprocal separation.
The constant is independent of the window and its separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ} {p : Fin n → Space} {u : Space} {f : Fin N → ℝ} {W : ℕ → List (Label N)}
  {d r B K : ℝ} {a : Fin 3} {b : Fin n → Bool} {g : Fin n → Fin N → ℝ} {φ : Space → ℝ}

theorem Context.window_bound (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hW : Located i p W) (hd : 0 < d) (hsep : ∀ y ∈ tsupport φ, ∀ k, d ≤ ‖y - p k‖) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x ∈ (sample R L φ).support,
      |mean i j ν R (leg f x :: W R)| ≤ C := by
  obtain ⟨κ,Λ,m,hκ,h1⟩ := hW
  obtain ⟨C,hC,h2⟩ := H.bound (m+1) (min κ (d/4)) (max Λ (2*L)) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [h1,h2,half_small hd] with R h3 h4 hR x hx
  refine h4 _ ?_ (by simp only [List.length_cons]; exact Nat.add_le_add_right h3.1 1)
  have h5 := h3.2.1.mono (min_le_left κ (d/4)) (le_max_left Λ (2*L))
  refine ⟨fun e he => ?_,fun e he => ?_,List.pairwise_cons.mpr ⟨fun e he => ?_,h5.gap⟩⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hf,by simp [leg]⟩
    · exact h5.good _ he
  · rcases List.mem_cons.mp he with rfl | he
    · exact site_norm hR.1 ((Tensor.norm_point_le hR.1 (sample_support hx).1).trans (le_max_right _ _))
    · exact h5.size _ he
  · obtain ⟨k,hk⟩ := h3.2.2 _ he
    rw [hk]
    refine dist_lower hR.1 ?_
    change 2 * min κ (d/4) ≤ ‖point R x - point R (corner R (p k))‖
    linarith [hsep _ (sample_support hx).2 k,min_le_right κ (d/4),
      norm_sub_le_norm_sub_add_norm_sub (point R x) (point R (corner R (p k))) (p k),
      Tensor.norm_corner_le hR.1 (p k),hR.2]

theorem Context.window_scale (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hr : 0 < r)
    (ha : ∀ k l, k ≠ l → p k a ≠ p l a) (hu : ∀ k, u a ≠ p k a)
    (hs : ∀ k, 4 * r < ‖u - p k‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (φ : Space → ℝ) (d B K : ℝ),
      0 < d → 0 < B → 0 < K → (∀ y, |φ y| ≤ K) →
      (∀ᶠ R in atTop, ((sample R L φ).sum fun _ r => |r|) ≤ B) →
      (∀ y ∈ tsupport φ, d ≤ ‖y - u‖ ∧ ∀ k, d ≤ ‖y - p k‖) →
      ∀ᶠ R in atTop, |test i j ν f (position b g p) L R φ| ≤ C * B / d := by
  obtain ⟨C,hC,h1⟩ := H.scale_one hf hg hr ha hu hs
  have hin : Function.Injective p := by
    intro k l h
    exact by_contra fun hkl => ha k l hkl (by rw [h])
  refine ⟨2 * C * (1 + n),by positivity,fun L φ d B K hd hB hK hφ hw hsep => ?_⟩
  have h2 := H.window_bound hf (position_table hg hin) hd (fun y hy => (hsep y hy).2) L
  let M := C * ((1 + n) * d⁻¹)
  have hM : 0 < M := by unfold M; positivity
  have h3 : ∀ᵐ y : Space, y ∈ tsupport φ → ∀ᶠ R in atTop,
      |mean i j ν R (leg f (corner R y) :: position b g p R)| ≤ M := by
    filter_upwards [ae_all_iff.mpr (fun k => plane_null a (p k a)),plane_null a (u a)]
      with y hy hyu hys
    filter_upwards [h1 y hy hyu] with R h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [add_mul,one_mul]
    refine add_le_add (by simpa only [one_div] using one_div_le_one_div_of_le hd (hsep y hys).1) ?_
    rw [← nsmul_eq_mul]
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.sum_le_card_nsmul Finset.univ (fun k => ‖y - p k‖⁻¹) d⁻¹ (fun k _ => by
        simpa only [one_div] using one_div_le_one_div_of_le hd ((hsep y hys).2 k))
  have h4 := excess_sum hM hB hK hφ hw h2 h3
  filter_upwards [h4] with R h5
  rw [test_eq,probe_sum]
  exact h5.trans_eq (by dsimp only [M]; ring)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
