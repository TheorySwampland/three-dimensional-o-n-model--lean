module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Color

/-! Local boundedness after removing the magnetic vacuum contraction.
Both endpoints may move independently in a neighborhood of the center.
The chart used to separate them from the spectators is fixed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Permutes Word)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}
    {x a b u : Point 2} {h : ℝ}

private theorem eventually_chart (hx : x + a ≠ 0) (ht : chart a b x 0 < 0) :
    ∀ᶠ p in 𝓝 x, p + a ≠ 0 ∧ chart a b p 0 < 0 := by
  have h₁ : ContinuousAt (fun p => p + a) x := continuousAt_id.add continuousAt_const
  have h₂ : ContinuousAt (fun p => chart a b p 0) x :=
    (continuous_apply _).continuousAt.comp (chart_continuous hx b)
  exact (h₁.eventually_ne hx).and (h₂.eventually (gt_mem_nhds ht))

private theorem cross_bound (hx : x + a ≠ 0) (ht : chart a b x 0 < 0)
    (Δ : ℝ) (D : ℝ) {F : ℝ} (hF : 0 < F) :
    ∃ C : ℝ, ∀ᶠ z : Point 2 × Point 2 in 𝓝 (x, x),
      Real.sqrt (cross Δ (chart a b z.1) (chart a b z.2) * D) /
        (magnification Δ a z.1 z.2 * F) ≤ C := by
  have ht₁ := (chart_continuous hx b).comp (x := (x, x)) (f := Prod.fst)
    continuous_fst.continuousAt
  have ht₂ := (chart_continuous hx b).comp (x := (x, x)) (f := Prod.snd)
    continuous_snd.continuousAt
  have hc := (continuous_cross ht Δ).comp (x := (x, x))
    (f := fun z : Point 2 × Point 2 => (chart a b z.1, chart a b z.2)) (ht₁.prodMk_nhds ht₂)
  have hr := continuous_radius.comp (continuous_id.add (continuous_const (y := a)))
  have hm : ContinuousAt (fun z : Point 2 × Point 2 => magnification Δ a z.1 z.2) (x, x) :=
    ((hr.comp continuous_fst).continuousAt.mul (hr.comp continuous_snd).continuousAt).rpow_const
      (Or.inl (mul_pos (radius_pos hx) (radius_pos hx)).ne')
  have hlim := (hc.mul (continuousAt_const (y := D))).sqrt.div
    (hm.mul (continuousAt_const (y := F))) (mul_pos (magnification_pos hx hx Δ) hF).ne'
  exact ⟨_, hlim.eventually_le_const (lt_add_one _)⟩

/-- A single constant works for either magnetic component and for any
distinct endpoints approaching the isolated center. -/
theorem connected_bounded
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hx : Function.Injective (Fin.cons x y)) :
    ∃ C : ℝ, ∀ᶠ z : Point 2 × Point 2 in 𝓝 (x, x),
      Function.Injective (Fin.cons z.1 (Fin.cons z.2 y)) →
      ∀ i, |connected G Δ l y i z.1 z.2| ≤ C := by
  obtain ⟨a, b, hx0, hn, hneg, hpos⟩ := isolate hx
  let w : Word := {
    length := n
    label := reflected l (shift a y)
    point := chart a b ∘ y
    distinct := (chart_injective a b).comp (Fin.cons_injective_iff.mp hx).2
    positive := hpos }
  have hF := factor_pos (y := shift a y) l hn Δ
  obtain ⟨C, hC⟩ := cross_bound hx0 hneg Δ (reflectedPairing G w w) hF
  have hch := eventually_chart hx0 hneg
  refine ⟨C, ?_⟩
  filter_upwards [hC, (continuous_fst.tendsto (x, x)).eventually hch,
    (continuous_snd.tendsto (x, x)).eventually hch] with z hz hp hq hd i
  have hne : z.1 ≠ z.2 := fun e => (Fin.cons_injective_iff.mp hd).1 ⟨0, e.symm⟩
  have hb := plane_covariance hm h0 hu hw he hr hS i hp.2 hq.2 ((chart_injective a b).ne hne) w
  change |connected G Δ (reflected l (shift a y)) (chart a b ∘ y) i (chart a b z.1)
    (chart a b z.2)| ≤ _ at hb
  have hM := mul_pos (magnification_pos hp.1 hq.1 Δ) hF
  rw [connected_chart ht (hi _ _ hl) i (hi _ _ ((count_pair l i).trans hl))
    hd hp.1 hq.1 hn, abs_mul, abs_of_pos hM, mul_comm] at hb
  exact ((le_div_iff₀ hM).mpr hb).trans hz

theorem pair_sub (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2)
    (hu : radius u = 1) (hh : 0 < h) :
    pair G Δ l y x u h - G n l y = (2 * h) ^ (2 * Δ) / 2 *
      ∑ i : Fin 2, connected G Δ l y i (x + h • u) (x - h • u) := by
  have hpow : power Δ (x + h • u) (x - h • u) = ((2 * h) ^ (2 * Δ))⁻¹ := by
    rw [power, chord _ _ hh, hu, mul_one, neg_mul, Real.rpow_neg (by positivity)]
  simp only [pair, connected, hpow, Fin.sum_univ_two]
  have hne := (Real.rpow_pos_of_pos (mul_pos zero_lt_two hh) (2 * Δ)).ne'
  field_simp
  ring

/-- Vacuum subtraction gives order h^(2Δ) in the normalized pair.
No bound on a derivative at a collision enters this estimate. -/
theorem pair_sub_bound
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hx : Function.Injective (Fin.cons x y))
    (hu' : radius u = 1) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), |pair G Δ l y x u h - G n l y| ≤ C * h ^ (2 * Δ) := by
  obtain ⟨C, hC⟩ := connected_bounded hm h0 hu hw he hr hS ht hi hl hx
  have hc : Continuous fun h : ℝ => (x + h • u, x - h • u) := by fun_prop
  have hz := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_smul, add_zero, sub_zero] at hz
  refine ⟨(2 : ℝ) ^ (2 * Δ) * C, ?_⟩
  filter_upwards [hz.eventually hC, eventually_pair hx hu', self_mem_nhdsWithin] with h hb hd hh
  change 0 < h at hh
  rw [pair_sub _ _ _ _ _ hu' hh, abs_mul, abs_of_pos (by positivity : 0 < (2 * h) ^ (2 * Δ) / 2),
    Fin.sum_univ_two]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hb hd 0) (hb hd 1)))
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hh.le]
  ring

theorem small_on_of_wick (hd : 1 / 2 < Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (y : Config 2 n) :
    SmallOn G Δ l y :=
  small_on_of_power hd fun _ hx _ hv => pair_sub_bound hm h0 hu hw he hr hS ht hi hl hx hv

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
