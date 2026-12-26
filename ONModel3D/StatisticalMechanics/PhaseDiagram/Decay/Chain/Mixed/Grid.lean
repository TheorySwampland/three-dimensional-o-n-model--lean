module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Calm

/-! Remove the exceptional finite grid of blocked projections. Its contributions are
bounded by the mass of the cutoff Laplacians times the mixed-word bound. The covering
argument is that of `Chain.calm`. -/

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

theorem Context.calm_cover (A : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hL : 1 ≤ L) (hs : tsupport φ ⊆ ball 0 L) (hp : Function.Injective p)
    (hu : ∀ u ∈ tsupport φ, ∃ a : Fin 3, ∀ l, u a ≠ p l a) : Calm i j ν L f κ Λ p φ := by
  classical
  have h1 (u : Space) : ∃ r : ℝ, 0 < r ∧ (u ∈ tsupport φ → Loose p u r) := by
    by_cases h : u ∈ tsupport φ
    · obtain ⟨a,ha⟩ := hu u h
      obtain ⟨r,hr⟩ := exists_loose hp ha
      exact ⟨r,hr.1,fun _ => hr⟩
    · exact ⟨1,one_pos,fun h' => absurd h' h⟩
  choose r hr hg using h1
  obtain ⟨T,hT,hcov⟩ := hc.elim_nhds_subcover (fun u => ball u (r u / 2)) fun u _ =>
    ball_mem_nhds u (half_pos (hr u))
  have h2 : ∀ T : Finset Space, (∀ u ∈ T, Loose p u (r u)) → ∀ ψ : Space → ℝ, ContDiff ℝ 2 ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L → tsupport ψ ⊆ ⋃ u ∈ T, ball u (r u / 2) →
        Calm i j ν L f κ Λ p ψ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ ψ _ _ _ h3
      refine calm_zero fun x => image_eq_zero_of_notMem_tsupport fun hx => ?_
      simpa using h3 hx
    | insert u T _ ih =>
      intro hT ψ hψ hψc hψs h3
      have h4 := hr u
      have h5 : 0 < r u / 2 := half_pos h4
      rw [← core_add_rest (r u / 2) u ψ]
      refine Calm.add (contDiff_core hψ _ _) (contDiff_rest hψ _ _) ?_ ?_
      · obtain ⟨_,⟨a,ha⟩,_⟩ := hT u (Finset.mem_insert_self u T)
        refine A.calm_near hf hκ Λ (contDiff_core hψ _ _) hψc.mul_right hL
          (fun x hx => hψs (core_region h5 hx).1) h4 (fun x hx => ?_) ha
        exact closedBall_subset_closedBall (by linarith) (core_region h5 hx).2
      · refine ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) _ (contDiff_rest hψ _ _)
          hψc.mul_right (fun x hx => hψs (rest_region h5 hx).1) fun x hx => ?_
        obtain ⟨h6,h7⟩ := rest_region h5 hx
        have h8 := h3 h6
        simp only [Finset.mem_insert,mem_iUnion,exists_prop] at h8 ⊢
        obtain ⟨v,rfl | hv,hxv⟩ := h8
        · exact absurd hxv h7
        · exact ⟨v,hv,hxv⟩
  exact h2 T (fun u hu => hg u (hT u hu)) φ hφ hc hs hcov

theorem probe_bound {R : ℕ} {W : List (Label N)} {M : ℝ} {v : Site →₀ ℝ}
    (h : ∀ y ∈ v.support, |mean i j ν R (leg f y :: W)| ≤ M) :
    |probe i j ν R f W v| ≤ (v.sum fun _ r => |r|) * M := by
  rw [probe_sum,Finsupp.sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h y hy) (abs_nonneg _)

theorem Context.core_small (A : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hp : Function.Injective p) (hu : ∀ l, p l ≠ u) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z : ℕ × (Fin m → Space) in atTop ×ˢ 𝓝 p, ∀ W : List (Label N),
      W.length ≤ m → Table i κ Λ z.1 W → (∀ d ∈ W, ∃ k, point z.1 d.site = z.2 k) →
        |probe i j ν z.1 f W (sample z.1 L (laplacian (core ε u φ)))| ≤ η := by
  let q : Fin (m + 1) → Space := Fin.cons u p
  have hq : Function.Injective q := Fin.cons_injective_iff.mpr ⟨fun ⟨l,hl⟩ => hu l hl,hp⟩
  obtain ⟨r,hr,hsep⟩ := exists_separation hq
  obtain ⟨M,_,hM⟩ := A.bound (m + 1) (min κ r) (max Λ (‖u‖ + r)) (by positivity)
  obtain ⟨H,hH,h1⟩ := exists_core_bound hφ hc u
  let ε := min (min 1 (r / 2)) (η / (100 * H * (|M| + 1)))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε * (100 * H * (|M| + 1)) ≤ η := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨ε,hε,?_⟩
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (1 / (3 / 2 * ε))
  filter_upwards [eventually_near hr p,(eventually_ge_atTop R₁).prod_inl (𝓝 p),hM.prod_inl (𝓝 p)]
    with z hz hz1 hM W hn hW hx
  have hR1 : 1 ≤ 3 / 2 * ε * z.1 := by
    rw [div_le_iff₀ (by positivity)] at hR₁
    have h2 : (R₁:ℝ) ≤ z.1 := by exact_mod_cast (show R₁ ≤ z.1 from hz1)
    nlinarith
  have hball : tsupport (laplacian (core ε u φ)) ⊆ closedBall u (3 / 2 * ε) :=
    fun y hy => (core_region hε (tsupport_laplacian _ hy)).2
  have h2 := weight_ball hball (h1 ε hε hε1) (by positivity) hR1 true (L := L)
  refine (probe_bound (M := |M|) fun y hy => ?_).trans ?_
  · have h3 := hball (sample_support hy).2
    rw [mem_closedBall,dist_eq_norm] at h3
    refine (hM _ ?_ (by simp; omega)).trans (le_abs_self _)
    have hv : Table i (min κ r) (max Λ (‖u‖ + r)) z.1 [leg f y] := by
      refine ⟨fun d hd => ?_,fun d hd => ?_,by simp⟩
      · rw [List.mem_singleton.mp hd]
        exact ⟨hf,by simp [leg]⟩
      · rw [List.mem_singleton.mp hd]
        exact site_norm hz.1 (le_trans (le_of_lt (by
          linarith [norm_le_norm_sub_add (point z.1 y) u] : ‖point z.1 y‖ < ‖u‖ + r)) (le_max_right _ _))
    refine hv.append (hW.mono (min_le_left _ _) (le_max_left _ _)) fun d hd d' hd' => ?_
    rw [List.mem_singleton.mp hd]
    obtain ⟨l,hl⟩ := hx _ hd'
    refine dist_lower hz.1 ?_
    change _ ≤ ‖point z.1 y - point z.1 d'.site‖
    rw [hl]
    have h4 : 4 * r ≤ ‖u - p l‖ := hsep 0 l.succ (Fin.succ_ne_zero _).symm
    have h5 := norm_sub_le_norm_sub_add_norm_sub u (point z.1 y) (p l)
    rw [norm_sub_rev u (point z.1 y)] at h5
    linarith [norm_sub_le_norm_sub_add_norm_sub (point z.1 y) (z.2 l) (p l),
      hz.2 l,min_le_right κ r]
  · refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg M)).trans ?_
    have h3 : 27 * (3 / 2 * ε) ^ 3 * (H / ε ^ 2) = 27 * (27 / 8) * H * ε := by
      field_simp
      ring
    rw [h3]
    have h4 : 0 ≤ ε * H * |M| := by positivity
    have h5 : 0 ≤ ε * H := by positivity
    nlinarith

theorem Context.calm (A : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hκ : 0 < κ) (Λ : ℝ) (hL : 1 ≤ L)
    (hp : Function.Injective p) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 L) (hd : ∀ l, p l ∉ tsupport φ) : Calm i j ν L f κ Λ p φ := by
  classical
  have h1 : ∀ S : Finset Space, ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 L → (∀ l, p l ∉ tsupport φ) →
      (∀ u ∈ tsupport φ, u ∉ S → ∃ a : Fin 3, ∀ l, u a ≠ p l a) → Calm i j ν L f κ Λ p φ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro φ hφ hc hs _ h1
      exact A.calm_cover hf hκ Λ hφ hc hL hs hp fun u hu => h1 u hu (Finset.notMem_empty u)
    | insert u S _ ih =>
      intro φ hφ hc hs hd h1
      by_cases hu : u ∈ tsupport φ
      · intro η hη
        obtain ⟨ε,hε,h2⟩ := A.core_small (L := L) hf hκ Λ hφ hc hp
          (fun l hl => hd l (hl ▸ hu)) (half_pos hη)
        have h3 := ih (rest ε u φ) (contDiff_rest hφ _ _) hc.mul_right
          (fun x hx => hs (rest_region hε hx).1) (fun l hl => hd l (rest_region hε hl).1)
          (fun v hv hvS => h1 v (rest_region hε hv).1 fun hv' => by
            rcases Finset.mem_insert.mp hv' with rfl | hv'
            · exact (rest_region hε hv).2 (mem_ball_self hε)
            · exact hvS hv') (η / 2) (half_pos hη)
        filter_upwards [h2,h3] with z h2 h3 W hn hW hx
        rw [← core_add_rest ε u φ,laplacian_add (contDiff_core hφ _ _) (contDiff_rest hφ _ _),map_add]
        exact (abs_add_le _ _).trans (by linarith [h2 _ hn hW hx,h3 _ hn hW hx])
      · exact ih φ hφ hc hs hd fun v hv hvS => h1 v hv fun hv' => by
          rcases Finset.mem_insert.mp hv' with rfl | hv'
          · exact hu hv
          · exact hvS hv'
  let S : Finset Space := (Finset.univ : Finset (Fin 3 → Fin m)).image fun t =>
    WithLp.toLp 2 fun a => p (t a) a
  refine h1 S φ hφ hc hs hd fun u _ hu => ?_
  by_contra! h2
  choose t ht using h2
  exact hu (Finset.mem_image.mpr ⟨t,Finset.mem_univ t,by
    ext a
    exact (ht a).symm⟩)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
