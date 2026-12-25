module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Order

/-! The inputs of the average mass of two double labels with at most one far leg,
replica/reserve.md: the upper bound for one double label and the order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window window unit unit_nonneg two)
open Tensor (point)
open Threshold (BoundaryState)
open Ratio (relative relative_pos Steady Smooth IsSource)
open Ratio.Far (seed seed_nonneg seed_support sum_seed isSource_seed)
open Ratio.Trace (slide slide_apply slide_support)
open Far.Mixed (Lower First IsCore pair share share_zero)
open Decay.Graph.State (mass)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem source_slide {p : Window} {r s : ℕ} (hp : IsSource p r) {x : Site} (hx : x ∈ box s) :
    IsSource (slide x p) (r + s) where
  nonneg z := by rw [slide_apply]; exact hp.nonneg (z - x)
  total := by
    have h1 : (slide x p).sum (fun _ c => c) = p.sum fun _ c => c :=
      Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
    exact h1.trans hp.total
  support := slide_support hp.support hx

/-- The averaged double labels are the replaced ones plus the replacement. -/
theorem charged_split (B : Finset Site) (α β : Site → ℝ) (φ : Window) (σ : SpinConfiguration N) :
    charged i j B (fun x => (α x : ℂ)) 0 φ σ = charged i j B (fun x => (α x : ℂ))
      (fun x => ((-β x : ℝ) : ℂ)) φ σ + charged i j B 0 (fun x => (β x : ℂ)) φ σ := by
  rw [charged, charged, charged, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.zero_apply, zero_mul, add_zero, zero_add]
  push_cast
  ring

theorem order_zero (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) (hr : Far.Replace i j ν) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ U, IsCore i j ν (1 / 16) (1 / 8) C Q U →
      Lower i j ν (1 / 16) (1 / 8) C ε U 0 := by
  have hs := setting hN h hij hq
  set e := min ε 1 / 16 with he
  have he0 : 0 < e := by have := lt_min hε one_pos; positivity
  have he1 : e ≤ 1 / 16 := by rw [he]; linarith [min_le_right ε 1]
  have heε : 8 * e ≤ ε := by rw [he]; linarith [min_le_left ε 1]
  obtain ⟨Q₁, hquiet⟩ := quiet_near hN h hij hq C (K := e ^ 2 / 3) (by positivity)
  obtain ⟨M, n₁, hmass⟩ := mass_sharp h hij hs hu hm C he0
  obtain ⟨M₂, n₂, hclose⟩ := response_close h hij hs.newton (1 / 8) C (by norm_num : (0:ℝ) < 1 / 16)
    4 he0
  refine ⟨Q₁ + M + M₂, fun Q hQ U hU => ?_⟩
  obtain ⟨k, hk⟩ := replace_small hN h hij hq hr C Q he0
  have hrep := hk (1000 * 2 ^ k) (by have := (Nat.lt_two_pow_self (n := k)).le; omega)
  have hnear := ((Ratio.near_tendsto (relative_pos h hij) hu Q).sub_const 1).abs
  rw [sub_self, abs_zero] at hnear
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp (((hU.2.and (hquiet Q (by omega) k)).and hrep).and
    (hnear.eventually (gt_mem_nhds he0)))
  refine ⟨1, one_pos, 1, one_pos, 0, n₁ + n₂ + n₃ + k, fun m hm n _ _ _ W _ => ?_⟩
  obtain ⟨⟨⟨hUm, hquiet⟩, hrep⟩, hnear⟩ := hn₃ m (by omega)
  have hquiet := hquiet (U m) hUm
  have hrep := hrep (U m) hUm
  have hdiv : 2 ^ m / (1000 * 2 ^ k) = 2 ^ (m - k) / 1000 := by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, Nat.pow_div (by omega) two_pos]
  rw [hdiv] at hrep
  set φ := seed (2 ^ (m - k) / 1000) with hφ
  set r := relative i j ν m
  have hr0 : 0 < r := relative_pos h hij m
  set s := seed (2 ^ m)
  set B := box (2 ^ m)
  have hs0 (y : Site) : 0 ≤ s y := seed_nonneg _ y
  have hs1 : ∑ y ∈ B, s y = 1 := sum_seed subset_rfl
  have hφ0 (x : Site) : 0 ≤ slide x φ := fun z => by rw [slide_apply]; exact seed_nonneg _ _
  -- the smoothed labels are free
  have hresp (x : Site) (hx : x ∈ B) : |two i j ν (slide x φ) (U m) - 1| ≤ e := by
    refine two_source (source_slide (isSource_seed _) hx) fun y hy => ?_
    have h1 := (source_slide (isSource_seed (2 ^ (m - k) / 1000)) hx).support hy
    have h2 : y ∈ box (2 * 2 ^ m) := by
      refine Ratio.box_mono ?_ h1
      have h3 : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (Nat.sub_le m k)
      have h4 := Nat.div_le_self (2 ^ (m - k)) 1000
      omega
    refine (hclose m (by omega) (m + Q) (by omega) (U m) hUm y ?_).1
    have h5 := Tensor.norm_point_le (L := 2) (Nat.two_pow_pos m) h2
    norm_num at h5
    exact h5
  have hone (y : Site) (hy : y ∈ B) : (1 - e) ^ 2 * r ≤ mass i j ν (U m) {unit y, unit y} := by
    have h1 := (abs_le.mp (hmass m (by omega) (m + Q) (by omega) (U m) hUm y hy)).1
    have h2 := (abs_le.mp hnear.le).1
    rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hr0] at h2
    have h3 : (1 - e) * ((1 - e) * r) ≤ (1 - e) * relative i j ν (m + Q) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hfour (y : Site) (hy : y ∈ B) (x : Site) (hx : x ∈ B) : (1 - 6 * e) * r ≤
      mass i j ν (U m) {unit y, unit y, slide x φ, slide x φ} := by
    have h1 := abs_le.mp (hresp x hx)
    have h2 := free_two h hij (hU.1 m) (hφ0 x) (P := {unit y, unit y}) (by simp [unit_nonneg]) he0.le
      (by
        have h3 := hquiet x hx
        have h4 : (Multiset.card ({unit y, unit y} : Multiset Window) : ℝ) = 2 := by norm_num
        rw [h4]
        linarith) (show e ≤ two i j ν (slide x φ) (U m) by linarith [h1.1])
    have h3 : slide x φ ::ₘ slide x φ ::ₘ ({unit y, unit y} : Multiset Window) =
        {unit y, unit y, slide x φ, slide x φ} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    rw [h3] at h2
    refine le_trans ?_ h2
    have h4 : (1 - 2 * e) ^ 2 ≤ (two i j ν (slide x φ) (U m) - e) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [h1.1]) 2
    calc (1 - 6 * e) * r ≤ (1 - 2 * e) ^ 2 * ((1 - e) ^ 2 * r) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hr0.le
          nlinarith [sq_nonneg e, mul_nonneg he0.le (sq_nonneg e), sq_nonneg (e ^ 2)]
      _ ≤ _ := mul_le_mul h4 (hone y hy) (by positivity) (sq_nonneg _)
  -- the three pairings
  set D := charged (N := N) i j B (fun x => ((s x / r : ℝ) : ℂ)) 0 φ with hD
  set E := charged (N := N) i j B (fun x => ((s x / r : ℝ) : ℂ)) (fun x => ((-s x : ℝ) : ℂ)) φ with hE
  set T := charged (N := N) i j B 0 (fun x => (s x : ℂ)) φ with hT
  have hsplit (σ : SpinConfiguration N) : D σ * D σ = E σ * D σ + D σ * T σ := by
    have h1 : D σ = E σ + T σ := charged_split B (fun x => s x / r) s φ σ
    nth_rewrite 1 [h1]
    ring
  have hcD : Continuous D := continuous_charged _ _ _ _
  have hcE : Continuous E := continuous_charged _ _ _ _
  have hcT : Continuous T := continuous_charged _ _ _ _
  have p1 : pairing i j ν (U m) 4 (fun σ => D σ * D σ) =
      pairing i j ν (U m) 4 (fun σ => E σ * D σ) + pairing i j ν (U m) 4 fun σ => D σ * T σ := by
    rw [← pairing_add (U m) 4 (F := fun σ => E σ * D σ) (G := fun σ => D σ * T σ) (hcE.mul hcD)
      (hcD.mul hcT)]
    congr 1
    funext σ
    exact hsplit σ
  have p2 : -e ≤ pairing i j ν (U m) 4 fun σ => E σ * D σ := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrep)).1
    rw [pairing, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    norm_num [Nat.factorial]
    linarith
  have p3 : 1 - 6 * e ≤ pairing i j ν (U m) 4 fun σ => D σ * T σ := by
    rw [hD, hT, pairing_charged_mixed]
    calc 1 - 6 * e = ∑ y ∈ B, ∑ x ∈ B, s y * s x * (1 - 6 * e) := by
          simp only [← sum_mul, ← mul_sum, hs1, mul_one, one_mul]
      _ ≤ _ := sum_le_sum fun y hy => sum_le_sum fun x hx => by
          have h1 := mul_le_mul_of_nonneg_left (hfour y hy x hx)
            (mul_nonneg (div_nonneg (hs0 y) hr0.le) (hs0 x))
          refine le_trans (le_of_eq ?_) h1
          field_simp
  have p4 : ∑ y ∈ B, ∑ y' ∈ B, s y * s y' * share i j ν (pair y y') (U m) W 0 =
      r ^ 2 * pairing i j ν (U m) 4 fun σ => D σ * D σ := by
    rw [hD, pairing_charged_double, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    rw [share_zero rfl]
    change s y * s y' * mass i j ν (U m) {unit y, unit y, unit y', unit y'} = _
    field_simp
  rw [p4, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  rw [p1, Nat.choose_zero_right, Nat.cast_one]
  linarith

/-- The inputs of the average mass with at most one far leg, from the outputs of the module
`Selector`. -/
theorem first (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Combine.Quadratic ν)
    (hu : Steady i j ν) (hm : Smooth i j ν) (hr : Far.Replace i j ν) (C : ℝ) :
    First i j ν (1 / 16) (1 / 8) C := by
  intro ε hε
  obtain ⟨Q₁, h1⟩ := above hN h hij hq hu hm C hε
  obtain ⟨Q₂, h2⟩ := order_zero hN h hij hq hu hm hr C hε
  exact ⟨max Q₁ Q₂, fun Q hQ U hU => ⟨h1 Q ((le_max_left _ _).trans hQ) U hU.2,
    h2 Q ((le_max_right _ _).trans hQ) U hU⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
