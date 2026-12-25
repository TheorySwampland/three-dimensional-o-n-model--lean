module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.OneSided
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Window

/-! The covariance of both blocks with every amplitude of the slab at a record,
discovery/front.md (2) and the paragraph after it. The window lies behind the slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Ends of a cap seen from a site in front lie in the part where the window is one. -/
theorem weight_cap {φ : RealTest} {c s : ℝ} {L R : ℕ} (hR : 0 < R) (hs : s ≤ 1) (hs' : s ≤ c / 2)
    (h1 : ∀ y, -(L:ℝ) ≤ y 0 → y 0 ≤ -(c / 2) → (∀ k : Fin 3, k ≠ 0 → |y k| ≤ (L:ℝ) + 1) → φ y = 1)
    {x u : Site} (hx : ∀ k, |(x k : ℝ)| ≤ s * R) (hx₀ : 0 ≤ x 0) (hu : u ∈ cap c L R 0 (-1)) :
    weight φ R (u + x) = 1 := by
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  obtain ⟨h2, h3⟩ := mem_cap.mp hu
  have h4 (k : Fin 3) : |(u k : ℝ)| ≤ L * R := by
    have := (coord_le u k).trans h2
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have h5 : c * R ≤ -(u 0 : ℝ) := by simpa using h3
  have h6 : (0:ℝ) ≤ x 0 := by exact_mod_cast hx₀
  have he (k : Fin 3) : latticePoint ((R:ℝ)⁻¹) (u + x) k = ((u k : ℝ) + x k) / R := by
    simp [latticePoint, div_eq_inv_mul]
  refine h1 _ ?_ ?_ fun k _ => ?_
  · rw [he, le_div_iff₀ hR₀]
    linarith [(abs_le.mp (h4 0)).1]
  · rw [he, div_le_iff₀ hR₀]
    have h7 := mul_le_mul_of_nonneg_right hs' hR₀.le
    linarith [(abs_le.mp (hx 0)).2]
  · rw [he, abs_div, abs_of_pos hR₀, div_le_iff₀ hR₀]
    have h7 := mul_le_mul_of_nonneg_right hs hR₀.le
    linarith [abs_add_le (u k : ℝ) (x k), h4 k, hx k]

/-- The sum over the window contains the one-sided sum over a cap. -/
theorem pairs_window (p : Profile i j ν) (h : BoundaryState β ν) {S C : Finset Site}
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (hS : ∀ x ∉ S, f x = 0) {x : Site}
    (hC : ∀ u ∈ C, f (u + x) = 1) :
    pairs i j ν C C ≤ ∑ u ∈ S, ∑ v ∈ S, f u * f v * triple i j ν x u v := by
  have hsub : C.image (fun u => u + x) ⊆ S := Finset.image_subset_iff.mpr fun u hu => by
    by_contra hn
    have := hS _ hn
    rw [hC u hu] at this
    exact one_ne_zero this
  have hinj : Set.InjOn (fun u : Site => u + x) C := fun _ _ _ _ he => add_right_cancel he
  have hn (u v : Site) : 0 ≤ f u * f v * triple i j ν x u v :=
    mul_nonneg (mul_nonneg (hf u) (hf v)) (p.triple_nonneg _ _ _)
  calc pairs i j ν C C = ∑ u ∈ C.image (fun u => u + x), ∑ v ∈ C.image (fun u => u + x),
        f u * f v * triple i j ν x u v := by
        unfold pairs
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hC u hu, hC v hv, one_mul, one_mul, triple_translate h.stationary x, add_sub_cancel_right,
          add_sub_cancel_right]
    _ ≤ ∑ u ∈ C.image (fun u => u + x), ∑ v ∈ S, f u * f v * triple i j ν x u v :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hn u v
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => Finset.sum_nonneg fun v _ => hn u v

/-- The covariance of the first block with an amplitude is at most twice the variance. -/
theorem link_plane_le (h : IsSpinSymmetric ν) (hij : i ≠ j) (S : Finset Site) (f : Site → ℝ)
    (x : Site) : link ν.toMeasure (plane S f i j) (amp i j x) ≤
      2 * ∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure := by
  have h1 : (∫ σ, amp i j x σ ∂ν.toMeasure) = 0 := by
    rw [amp_plane, mean_add (continuous_plane _ _ i j) continuous_const, mean_plane h,
      single_mean h, integral_const, probReal_univ, one_smul]
    ring
  have ha : Continuous (amp (N := N) i j x) := by
    rw [amp_plane]
    exact (continuous_plane _ _ i j).add continuous_const
  have h2 (σ : SpinConfiguration N) : amp i j x σ ≤ 1 := by
    have h3 := Finset.sum_le_univ_sum_of_nonneg (s := ({i, j} : Finset (Fin N)))
      (f := fun k => (σ x).val k ^ 2) fun k => sq_nonneg _
    rw [Finset.sum_pair hij, square_sum] at h3
    have h4 : (0:ℝ) ≤ 2 / N := by positivity
    unfold amp
    linarith
  rw [link, h1, mul_zero, sub_zero, ← mean_plane (j := j) h]
  refine integral_mono (integrable ν ((continuous_plane S f i j).mul ha))
    (integrable ν (continuous_plane S f i j)) fun σ => ?_
  have h5 : 0 ≤ plane S f i j σ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_le_of_le_one_right h5 (h2 σ)

theorem slab_bounds {s : ℝ} {R : ℕ} {x : Site} (hx : x ∈ slab s s R) :
    (∀ k, |(x k : ℝ)| ≤ s * R) ∧ 0 ≤ x 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
  have h4 : |(x 0 : ℝ)| ≤ s * R := by
    rwa [abs_of_nonneg (by exact_mod_cast h0.le)]
  refine ⟨fun k => ?_, h0.le⟩
  fin_cases k
  exacts [h4, h2, h3]

theorem source_lower (h : Setting β ν i j) : SourceLower i j ν := by
  intro η hη hη' C₀
  have p := profile h.state h.ne
  have hsym := spinSymmetric_of_isotropic h.state.isotropic
  obtain ⟨c, m, L, R₁, hc, hm, hR₁, h₁⟩ :=
    one_sided (ρ := 1 + η) h.state h.ne (by linarith) (by linarith) C₀
  obtain ⟨φ, M, hφ, hB, hM, hφ₁, hφ₂, hφ₃⟩ := exists_window hc L
  obtain ⟨V, R₂, hV, hR₂, h₂⟩ := variance_upper (ρ := 1 + η) h.state h.ne (by linarith)
    (by linarith) C₀ hφ hφ₁ hM hφ₂
  have hN₃ : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  obtain ⟨q, hq, hqe⟩ : ∃ q : ℝ, 0 < q ∧ ((N:ℝ) - 2) / (2 * N) = q :=
    ⟨_, div_pos (by linarith) (by linarith), rfl⟩
  refine ⟨φ, hφ, hB, min 1 (c / 2), lt_min one_pos (by linarith), min_le_left _ _, q * m / V,
    by positivity, max R₁ R₂, fun R hR hrec => ?_⟩
  have hRpos : 0 < R := by omega
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hRpos
  have hlow := h₁ R (by omega) hrec
  have hup := h₂ R (by omega) hrec
  have hg := p.pos R
  have hb := p.double_pos R
  obtain ⟨S, hz, hS⟩ := exists_sites (N := N) hφ.compact hRpos
  have key (x : Site) (hx : ∀ k, |(x k : ℝ)| ≤ min 1 (c / 2) * R) (hx₀ : 0 ≤ x 0) :
      q * (m * R ^ 6 * axial i j ν R * double i j ν R) ≤
        q * ∑ u ∈ S, ∑ v ∈ S, weight φ R u * weight φ R v * triple i j ν x u v :=
    mul_le_mul_of_nonneg_left (hlow.trans (pairs_window p h.state (fun y => hφ.nonneg _) hz
      fun u hu => weight_cap hRpos (min_le_left _ _) (min_le_right _ _) hφ₃ hx hx₀ hu)) hq.le
  have hfin : q * m / V * double i j ν R * variance φ i ν R ≤
      q * (m * R ^ 6 * axial i j ν R * double i j ν R) := by
    refine (mul_le_mul_of_nonneg_left hup (by positivity)).trans_eq ?_
    field_simp
  rw [front_eq hS, rest_eq hS]
  refine ⟨?_, fun x hx => ?_⟩
  · have h3 := key 0 (fun k => by simp; positivity) le_rfl
    rw [← hqe, ← link_plane_amp hsym h.ne, hqe] at h3
    have h4 := h3.trans (link_plane_le hsym h.ne S _ 0)
    have h5 : 0 < q * (m * R ^ 6 * axial i j ν R * double i j ν R) := by positivity
    simp only [variance, hS]
    linarith
  · obtain ⟨h3, h4⟩ := slab_bounds hx
    have h5 := hfin.trans (key x h3 h4)
    rw [link_plane_amp hsym h.ne, link_others_amp hsym h.ne, hqe]
    exact ⟨h5, h5⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
