module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Quiet

/-! A localized Laplacian has negligible response if one axis separates its support
from the other labels. The convergence is uniform in the sites near the given positions. -/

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
  {L m : ℕ} {κ Λ : ℝ} {f : Fin N → ℝ} {p : Fin m → Space}
  {φ ψ : Space → ℝ} {u : Space}

open Metric Set
open Tensor (point_apply point_sub abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (laplacian compact_laplacian continuous_laplacian)

/-- Uniformity in a neighbourhood of the tuple of points. -/
def Calm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ)
    (f : Fin N → ℝ) (κ Λ : ℝ) (p : Fin m → Space) (φ : Space → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ z : ℕ × (Fin m → Space) in atTop ×ˢ 𝓝 p, ∀ W : List (Label N),
    W.length ≤ m → Table i κ Λ z.1 W →
      (∀ d ∈ W, ∃ k, point z.1 d.site = z.2 k) →
        |probe i j ν z.1 f W (sample z.1 L (laplacian φ))| ≤ η

theorem laplacian_add (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (R L : ℕ) :
    sample R L (laplacian fun x => φ x + ψ x) =
      sample R L (laplacian φ) + sample R L (laplacian ψ) := by
  have h (x : Space) : laplacian (fun x => φ x + ψ x) x = laplacian φ x + laplacian ψ x := by
    simpa using Tensor.laplacian_add_mul hφ hψ 1 x
  ext x
  simp only [Finsupp.add_apply,sample_apply,h]
  split_ifs
  · rw [add_div]
  · rw [add_zero]

theorem Calm.add (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (h : Calm i j ν L f κ Λ p φ)
    (h' : Calm i j ν L f κ Λ p ψ) : Calm i j ν L f κ Λ p fun x => φ x + ψ x := by
  intro η hη
  filter_upwards [h (η/2) (half_pos hη),h' (η/2) (half_pos hη)] with z h1 h2 W hn hW hx
  rw [laplacian_add hφ hψ,map_add]
  exact (abs_add_le _ _).trans (by linarith [h1 _ hn hW hx,h2 _ hn hW hx])

theorem calm_zero (h : ∀ x, φ x = 0) : Calm i j ν L f κ Λ p φ := by
  intro η hη
  refine .of_forall fun z W _ _ _ => ?_
  have h1 : sample z.1 L (laplacian φ) = 0 := by
    ext x
    rw [sample_apply,funext h,laplacian_const]
    simp
  rw [h1,map_zero,abs_zero]
  exact hη.le

theorem Context.calm_near (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : tsupport φ ⊆ closedBall u ρ) {a : Fin 3} (ha : ∀ l, 4 * ρ ≤ |p l a - u a|) :
    Calm i j ν L f κ Λ p φ := by
  intro η hη
  obtain ⟨B,hB⟩ := (compact_laplacian hc).exists_bound_of_continuous (continuous_laplacian hφ)
  obtain ⟨b,hab⟩ : ∃ b : Fin 3, a ≠ b := by
    fin_cases a
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩
  have hin (x : Space) (hx : x ∈ tsupport φ) (l : Fin 3) : |x l - u l| ≤ ρ := by
    have h1 := hu hx
    rw [mem_closedBall,dist_eq_norm] at h1
    exact (abs_apply_le (x - u) l).trans h1
  have h1 := H.wave_quiet hf (v := fun R => sample R L (laplacian φ)) hab (c := u a)
    (d := u b + ρ) (D := L) (B := 27 * L ^ 3 * B) hρ (by
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR' : (0:ℝ) < R := by exact_mod_cast hR
      refine ⟨weight_sample hB hL hR,fun x hx => ?_⟩
      have h2 := tsupport_laplacian φ (sample_support hx).2
      have h3 (l : Fin 3) : (x l : ℝ) = point R x l * R := by
        rw [point_apply,div_mul_cancel₀ _ hR'.ne']
      refine ⟨(norm_site_le hR x).trans (mul_le_mul_of_nonneg_right
        (mem_ball_zero_iff.mp (hs h2)).le hR'.le),?_,?_⟩
      · rw [h3,← sub_mul,abs_mul,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (hin _ h2 a) hR'.le
      · rw [h3]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hin _ h2 b)).2]) hR'.le)
    (fun Λ ε hε => potential_sample (c := u b + ρ) H.state H.ne H.free.newton hφ hc hs (by linarith)
      (fun x hx => by linarith [(abs_le.mp (hin x hx b)).2]) Λ hε)
    m (κ := min κ ρ) (Λ := Λ) (by positivity) (min_le_right _ _) hη
  filter_upwards [h1.prod_inl (𝓝 p),eventually_near hρ p] with z h2 h3 W hn hW hx
  have hR' : (0:ℝ) < z.1 := by exact_mod_cast h3.1
  refine h2 W hn (hW.mono (min_le_left _ _) le_rfl) fun d hd => ?_
  obtain ⟨k,hk⟩ := hx d hd
  have h4 : ‖point z.1 d.site - p k‖ ≤ ρ := by rw [hk]; exact h3.2 k
  have h5 := site_coord h3.1 h4 a
  have h6 : 4 * ρ * z.1 ≤ |p k a * z.1 - u a * z.1| := by
    rw [← sub_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (ha k) hR'.le
  have h7 := abs_sub_le (p k a * z.1) (d.site a) (u a * z.1)
  rw [abs_sub_comm (p k a * z.1) (d.site a : ℝ)] at h7
  linarith [mul_pos hρ hR']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
