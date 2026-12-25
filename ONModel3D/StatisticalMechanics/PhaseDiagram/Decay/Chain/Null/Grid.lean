module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Leg

/-! The finitely many points which share a coordinate with the word on every axis, item 4 of
the survey. A small ball around such a point costs its radius, by the bounds of words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase (Newton.slope)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian compact_laplacian)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (continuous_laplacian contDiff_slope)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L m : ℕ} {φ : Space → ℝ} {K : Fin m → Bool × Bool} {p : Fin m → Space} {ε : ℝ} {u : Space}

/-- The height of the Laplacian of the part in a small ball. -/
theorem exists_core_bound (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u : Space) :
    ∃ H : ℝ, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x,
      |laplacian (core ε u φ) x| ≤ H / ε ^ 2 := by
  obtain ⟨A,hA,h1⟩ := exists_cap_bound
  obtain ⟨B₀,hB₀⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨B₁,hB₁⟩ := (compact_laplacian hc).exists_bound_of_continuous (continuous_laplacian hφ)
  have h2 (l : Fin 3) : ∃ C : ℝ, ∀ x, ‖Newton.slope φ l x‖ ≤ C :=
    (hc.fderiv_apply (𝕜 := ℝ)
      (QuantumFieldTheory.SpinField.OrderedPhase.Newton.axis l)).exists_bound_of_continuous
        (contDiff_slope hφ l).continuous
  choose C hC using h2
  let B := |B₀| + |B₁| + ∑ l, |C l| + 1
  have hBl (l : Fin 3) : |C l| ≤ ∑ l, |C l| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (C l)) (Finset.mem_univ l)
  have hS : 0 ≤ ∑ l, |C l| := Finset.sum_nonneg fun l _ => abs_nonneg (C l)
  have hB : 0 < B := by positivity
  have hf (x : Space) : |φ x| ≤ B := (hB₀ x).trans (by
    simp only [B]
    linarith [le_abs_self B₀,abs_nonneg B₁])
  have hl (x : Space) : |laplacian φ x| ≤ B := (hB₁ x).trans (by
    simp only [B]
    linarith [le_abs_self B₁,abs_nonneg B₀])
  have hg (l : Fin 3) (x : Space) : |Newton.slope φ l x| ≤ B := (hC l x).trans (by
    simp only [B]
    linarith [le_abs_self (C l),hBl l,abs_nonneg B₀,abs_nonneg B₁])
  refine ⟨7 * (B * A) + B,by positivity,fun ε hε hε1 x => ?_⟩
  obtain ⟨h3,h4⟩ := h1 ε hε (x - u)
  have h5 (l : Fin 3) : Newton.slope (fun y => cap ε (y - u)) l x = Newton.slope (cap ε) l (x - u) := by
    simp only [Newton.slope]
    rw [fderiv_comp_sub]
  have h6 : laplacian (core ε u φ) x = φ x * laplacian (cap ε) (x - u) +
      2 * ∑ l, Newton.slope φ l x * Newton.slope (cap ε) l (x - u) +
        cap ε (x - u) * laplacian φ x := by
    have := laplacian_mul hφ (contDiff_cap_sub ε u) x
    rw [laplacian_translate] at this
    simp only [h5] at this
    exact this
  have h7 : |∑ l, Newton.slope φ l x * Newton.slope (cap ε) l (x - u)| ≤ 3 * (B * (A / ε)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ =>
      (?_ : _ ≤ B * (A / ε))).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (hg l x) (h4 l) (abs_nonneg _) hB.le
  have h8 : |φ x * laplacian (cap ε) (x - u)| ≤ B * (A / ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (hf x) h3 (abs_nonneg _) hB.le
  have h9 : |cap ε (x - u) * laplacian φ x| ≤ 1 * B := by
    rw [abs_mul,abs_of_nonneg (cap_nonneg _ _)]
    exact mul_le_mul (cap_le_one _ _) (hl x) (abs_nonneg _) zero_le_one
  have h10 : A / ε ≤ A / ε ^ 2 := by
    refine div_le_div_of_nonneg_left hA.le (by positivity) ?_
    nlinarith
  have h11 : B ≤ B / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hB.le (pow_le_one₀ hε.le hε1)
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  have h12 := abs_add_le (φ x * laplacian (cap ε) (x - u))
    (2 * ∑ l, Newton.slope φ l x * Newton.slope (cap ε) l (x - u))
  rw [abs_mul 2,abs_two] at h12
  have h13 := mul_le_mul_of_nonneg_left h10 hB.le
  calc _ ≤ 7 * (B * (A / ε ^ 2)) + B / ε ^ 2 := by linarith
    _ = _ := by ring

/-- The part in a small ball around a point off the word is small. -/
theorem core_small (hb : Bounded i j ν) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hp : Function.Injective p) (hu : ∀ l, p l ≠ u) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z : ℕ × (Fin m → Space) in atTop ×ˢ 𝓝 p, ∀ (s : Bool) (x : Fin m → Site),
      (∀ l, point z.1 (x l) = z.2 l) →
        |mean i j ν z.1 ((Piece.wave s L (laplacian (core ε u φ))).atom z.1 :: row K x)| ≤ η := by
  let q : Fin (m + 1) → Space := Fin.cons u p
  have hq : Function.Injective q := Fin.cons_injective_iff.mpr ⟨fun ⟨l,hl⟩ => hu l hl,hp⟩
  obtain ⟨r,hr,hsep⟩ := exists_separation hq
  obtain ⟨M,R₀,hM⟩ := hb (m + 1) r (‖q‖ + r) 1 hr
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
  filter_upwards [eventually_near hr p,(eventually_ge_atTop (max R₀ R₁)).prod_inl (𝓝 p)]
    with z hz hz1 s x hx
  have hR0 : R₀ ≤ z.1 := (le_max_left _ _).trans hz1
  have hR1 : 1 ≤ 3 / 2 * ε * z.1 := by
    rw [div_le_iff₀ (by positivity)] at hR₁
    have h2 : (R₁:ℝ) ≤ z.1 := by exact_mod_cast (le_max_right _ _).trans hz1
    nlinarith
  have hball : tsupport (laplacian (core ε u φ)) ⊆ closedBall u (3 / 2 * ε) :=
    fun y hy => (core_region hε (tsupport_laplacian _ hy)).2
  have h2 := weight_ball hball (h1 ε hε hε1) (by positivity) hR1 s (L := L)
  rw [mean_against]
  refine (against_window (M := |M|) continuous_const fun y hy => ?_).trans ?_
  · rw [← mean_against]
    have h3 := hball (sample_support hy).2
    rw [mem_closedBall,dist_eq_norm] at h3
    have h4 : Atom.site s y :: row K x = row (Fin.cons (false,s) K) (Fin.cons y x : Fin (m + 1) → Site) := by
      simp only [row,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
      rfl
    rw [h4]
    refine (hM z.1 hR0 _ (by simp [row]) (row_spread (p := q) hz.1 (fun l => ?_) hsep)).trans
      (le_abs_self M)
    refine Fin.cases ?_ (fun l => ?_) l
    · simp only [q,Fin.cons_zero]
      linarith
    · simp only [q,Fin.cons_succ]
      rw [hx]
      exact hz.2 l
  · refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg M)).trans ?_
    have h3 : 27 * (3 / 2 * ε) ^ 3 * (H / ε ^ 2) = 27 * (27 / 8) * H * ε := by
      field_simp
      ring
    rw [h3]
    have h4 : 0 ≤ ε * H * |M| := by positivity
    have h5 : 0 ≤ ε * H := by positivity
    nlinarith

/-- The mean is negligible for every potential whose support does not meet the points. -/
theorem calm (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hb : Bounded i j ν)
    (hw : SlabWord i j ν) (hK : Tensor.IsNewtonian i j ν fun n => n) (hL : 1 ≤ L)
    (hp : Function.Injective p) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 L) (hd : ∀ l, p l ∉ tsupport φ) : Calm i j ν L K p φ := by
  classical
  have h1 : ∀ S : Finset Space, ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 L → (∀ l, p l ∉ tsupport φ) →
      (∀ u ∈ tsupport φ, u ∉ S → ∃ a : Fin 3, ∀ l, u a ≠ p l a) → Calm i j ν L K p φ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro φ hφ hc hs _ h1
      exact calm_cover h hij hw hK hφ hc hL hs hp fun u hu => h1 u hu (Finset.notMem_empty u)
    | insert u S _ ih =>
      intro φ hφ hc hs hd h1
      by_cases hu : u ∈ tsupport φ
      · intro η hη
        obtain ⟨ε,hε,h2⟩ := core_small (L := L) (K := K) hb hφ hc hp
          (fun l hl => hd l (hl ▸ hu)) (half_pos hη)
        have h3 := ih (rest ε u φ) (contDiff_rest hφ _ _) hc.mul_right
          (fun x hx => hs (rest_region hε hx).1) (fun l hl => hd l (rest_region hε hl).1)
          (fun v hv hvS => h1 v (rest_region hε hv).1 fun hv' => by
            rcases Finset.mem_insert.mp hv' with rfl | hv'
            · exact (rest_region hε hv).2 (mem_ball_self hε)
            · exact hvS hv') (η / 2) (half_pos hη)
        filter_upwards [h2,h3] with z h2 h3 s x hx
        rw [← core_add_rest ε u φ,mean_sample_add (contDiff_core hφ _ _) (contDiff_rest hφ _ _)]
        exact (abs_add_le _ _).trans (by linarith [h2 s x hx,h3 s x hx])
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

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
