module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Smooth

/-! Polynomials which approximate a function near a compact set together with its
derivatives of first or second order, as used in
uniform-phase-diagram/center/sign.md, line 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial Metric Set
open scoped Topology ContDiff

/-- A smooth function near a compact set extends from a smaller neighbourhood to a
smooth function of compact support. -/
theorem exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {f : E → ℝ} (hf : ContDiffOn ℝ m f O) :
    ∃ g : E → ℝ, ContDiff ℝ m g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M, hM, hLM, hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨χ, h1, -, h2, h3⟩ := exists_contDiff_support_eq_eq_one_iff (n := (m : ℕ∞))
    isOpen_interior hL.isClosed hLM
  have hz (x : E) (hx : x ∉ M) : χ x = 0 := by
    by_contra h
    have : x ∈ Function.support χ := h
    rw [h2] at this
    exact hx (interior_subset this)
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · exact h1.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds hx))
    · have h4 : (fun x => χ x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hM.isClosed.isOpen_compl.mem_nhds fun h => hx (hMO h)] with y hy
        rw [hz y hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h4
  · exact HasCompactSupport.intro hM fun x hx => by rw [hz x hx, zero_mul]
  · filter_upwards [mem_interior_iff_mem_nhds.mp (hKL hx)] with y hy
    rw [(h3 y).mp hy, one_mul]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem fderiv_zero_out {g : EuclideanSpace ℝ κ → ℝ} {ρ : ℝ} (h : ∀ x, ρ < ‖x‖ → g x = 0)
    (e x : EuclideanSpace ℝ κ) (hx : ρ < ‖x‖) : fderiv ℝ g x e = 0 := by
  have h1 : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact h y hy
  rw [h1.fderiv_eq, fderiv_fun_const]
  rfl

omit [DecidableEq κ] in
theorem exists_radius {g : EuclideanSpace ℝ κ → ℝ} (hc : HasCompactSupport g)
    {K : Set (EuclideanSpace ℝ κ)} (hK : IsCompact K) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ x, ρ < ‖x‖ → g x = 0) ∧ ∀ x ∈ K, ‖x‖ ≤ ρ := by
  obtain ⟨r, hr⟩ := (hK.union hc).isBounded.exists_norm_le
  refine ⟨max r 1, one_pos.trans_le (le_max_right _ _), fun x hx => ?_, fun x hx =>
    (hr x (Or.inl hx)).trans (le_max_left _ _)⟩
  by_contra h
  exact absurd ((hr x (Or.inr (subset_tsupport _ h))).trans (le_max_left _ _)) (not_le.mpr hx)

theorem approx_one {O K : Set (EuclideanSpace ℝ κ)} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {f : EuclideanSpace ℝ κ → ℝ} (hf : ContDiffOn ℝ 1 f O) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial κ ℝ, ∀ x ∈ K, |value P x - f x| ≤ δ ∧
      ∀ k, |value (pderiv k P) x - fderiv ℝ f x (EuclideanSpace.single k 1)| ≤ δ := by
  obtain ⟨g, hg, hc, he⟩ := exists_extension (m := 1) hO hK hKO hf
  obtain ⟨ρ, hρ, hz, hKρ⟩ := exists_radius hc hK
  obtain ⟨p, hp⟩ := exists_kernel κ hρ
  have h1 := hp g hg.continuous hc hz δ hδ
  have h2 (k : κ) := hp (fun y => fderiv ℝ g y (EuclideanSpace.single k 1))
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
      (fderiv_zero_out hz _) δ hδ
  obtain ⟨n, h3, h4⟩ := (h1.and (eventually_all.mpr h2)).exists
  obtain ⟨P, hP⟩ := exists_blend (p n) g hg.continuous hc
  refine ⟨P, fun x hx => ⟨?_, fun k => ?_⟩⟩
  · rw [hP, ← (he x hx).eq_of_nhds]
    exact h3 x (hKρ x hx)
  · rw [value_pderiv (continuous_value _) hg hc hP, ← (he x hx).fderiv_eq]
    exact h4 k x (hKρ x hx)

theorem approx_two {O K : Set (EuclideanSpace ℝ κ)} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {f : EuclideanSpace ℝ κ → ℝ} (hf : ContDiffOn ℝ 2 f O) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial κ ℝ, ∀ x ∈ K, |value P x - f x| ≤ δ ∧
      ∀ k l, |value (pderiv l (pderiv k P)) x - fderiv ℝ (fun y => fderiv ℝ f y
        (EuclideanSpace.single k 1)) x (EuclideanSpace.single l 1)| ≤ δ := by
  obtain ⟨g, hg, hc, he⟩ := exists_extension (m := 2) hO hK hKO hf
  obtain ⟨ρ, hρ, hz, hKρ⟩ := exists_radius hc hK
  obtain ⟨p, hp⟩ := exists_kernel κ hρ
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let D (k : κ) (y : EuclideanSpace ℝ κ) : ℝ := fderiv ℝ g y (EuclideanSpace.single k 1)
  have hD (k : κ) : ContDiff ℝ 1 (D k) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDc (k : κ) : HasCompactSupport (D k) := hc.fderiv_apply ℝ _
  have hDz (k : κ) : ∀ x, ρ < ‖x‖ → D k x = 0 := fderiv_zero_out hz _
  have h1 := hp g hg.continuous hc hz δ hδ
  have h2 (k l : κ) := hp (fun y => fderiv ℝ (D k) y (EuclideanSpace.single l 1))
    (((hD k).continuous_fderiv one_ne_zero).clm_apply continuous_const) ((hDc k).fderiv_apply ℝ _)
      (fderiv_zero_out (hDz k) _) δ hδ
  obtain ⟨n, h3, h4⟩ :=
    (h1.and (eventually_all.mpr fun k => eventually_all.mpr (h2 k))).exists
  obtain ⟨P, hP⟩ := exists_blend (p n) g hg.continuous hc
  refine ⟨P, fun x hx => ⟨?_, fun k l => ?_⟩⟩
  · rw [hP, ← (he x hx).eq_of_nhds]
    exact h3 x (hKρ x hx)
  · have h5 (y) := value_pderiv (continuous_value _) hg1 hc hP k y
    have h6 : D k =ᶠ[𝓝 x] fun y => fderiv ℝ f y (EuclideanSpace.single k 1) :=
      ((he x hx).fderiv (𝕜 := ℝ)).mono fun y hy =>
        congrArg (fun L : EuclideanSpace ℝ κ →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hy
    rw [value_pderiv (continuous_value _) (hD k) (hDc k) h5, ← h6.fderiv_eq]
    exact h4 k l x (hKρ x hx)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
