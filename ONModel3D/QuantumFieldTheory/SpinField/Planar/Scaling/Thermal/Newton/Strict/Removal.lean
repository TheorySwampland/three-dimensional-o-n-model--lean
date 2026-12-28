module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Result
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Cross

/-! A negative fourth cumulant cannot be confined to collisions. The
pair-density comparison only uses order-zero control on compact sets
and the common translation symmetry of the limiting distribution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Strict

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open NonGaussian.Wick.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translateTest translateTest_apply)
open scoped Topology

variable {ν : ℕ → ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2}

theorem pair_nonneg (hm : RepresentsMoments μ S) (hj : Reconstruction.Joint ν a S) (i : Fin 2)
    (f g : RealTest) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ ω, ω (componentTest i f) * ω (componentTest i g) ∂μ.toMeasure := by
  obtain ⟨t, ht, he⟩ := pair_test hm i f g
  have h := hj.re_nonneg (fun _ => i) t (fun x => by
    rw [ht, Complex.ofReal_re]
    exact mul_nonneg (hf _) (hg _))
  rwa [he, Complex.ofReal_re] at h

theorem small_pair (hm : RepresentsMoments μ S) (hj : Reconstruction.Joint ν a S) (i : Fin 2)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport ⇑f) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : RealTest, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
      (∀ x ∈ tsupport ⇑g, ∀ y ∈ tsupport ⇑g, dist x y ≤ δ) →
      (∫ ω, ω (componentTest i g) * ω (componentTest i f) ∂μ.toMeasure) ≤ ε := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let K := Set.univ.pi (fun _ : Fin 2 => Metric.closedBall (0 : Point 2) (R+1))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC, hb⟩ := hj.compact_control hK
  let B := SchwartzMap.seminorm ℝ 0 0 f
  obtain ⟨n, hn⟩ := exists_nat_gt (C * B^2 / ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨v, δ, hδ, hv, hsep⟩ := separated_shifts n
  refine ⟨δ, hδ, ?_⟩
  intro g hg hgf hd
  obtain ⟨t, ht, he⟩ := pair_test hm i g f
  let T := ∑ j, translateTest (v j) t
  have hsupport (x : Config 2 2) (j : Fin n) (h : translateTest (v j) t x ≠ 0) :
      g (x 0 + v j) ≠ 0 ∧ f (x 1 + v j) ≠ 0 := by
    rw [translateTest_apply, ht, Ne, Complex.ofReal_eq_zero] at h
    exact mul_ne_zero_iff.mp h
  have hbT (x : Config 2 2) (hx : T x ≠ 0) : x ∈ K ∧ ‖T x‖ ≤ B^2 := by
    change (∑ j, translateTest (v j) t) x ≠ 0 at hx
    rw [sum_apply] at hx
    obtain ⟨j, _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hg', hf'⟩ := hsupport x j hj'
    constructor
    · intro k _
      have hfk : f (x k + v j) ≠ 0 := by
        fin_cases k
        · exact ((lt_of_le_of_ne (hg _) hg'.symm).trans_le (hgf _)).ne'
        · exact hf'
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_norm_add_norm_sub' (x k) (x k + v j)).trans
        (add_le_add (hR _ (subset_tsupport _ hfk)) (by simpa using hv j))
    · have heq : T x = translateTest (v j) t x := by
        unfold T
        rw [sum_apply]
        refine Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)
        by_contra hk
        have hdist := hd _ (subset_tsupport _ (hsupport x k hk).1) _ (subset_tsupport _ hg')
        rw [dist_add_left] at hdist
        exact (hsep k j hkj).not_ge hdist
      rw [heq, translateTest_apply, ht, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (hg _) (hf _)), sq]
      have hB (y) : f y ≤ B := (le_abs_self _).trans (SchwartzMap.norm_le_seminorm ℝ f y)
      exact mul_le_mul ((hgf _).trans (hB _)) (hB _) (hf _) (apply_nonneg _ _)
  have hbound := hb (fun _ => i) T (B^2) (sq_nonneg _)
    (fun x hx => (hbT x hx).1) (fun x => by
      by_cases hx : T x = 0
      · rw [hx, norm_zero]
        exact sq_nonneg _
      · exact (hbT x hx).2)
  have htr (j : Fin n) : S 2 (fun _ => i) (translateTest (v j) t) = S 2 (fun _ => i) t :=
    hj.translation
      (fun _ => i) (v j) t _ (translateTest_apply _ _)
  have h := (Complex.re_le_norm _).trans hbound
  simp only [T, map_sum, htr, he, Complex.re_sum, Complex.ofReal_re] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left (h.trans ((div_lt_iff₀ hε).mp hn).le) hn'

private theorem compact_bound (hm : RepresentsMoments μ S) (hj : Reconstruction.Joint ν a S)
    (i : Fin 2)
    (hn : ∀ g, IsQuartet g → fourthCumulant μ (EuclideanSpace.single i 1) g ≤ 0)
    (hz : ∀ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) →
      Pairwise (fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) →
      fourthCumulant μ (EuclideanSpace.single i 1) g = 0)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport ⇑f) (ε : ℝ) (hε : 0 < ε) :
    -fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) ≤
      6 * (2 * (pairMoment μ i f f * ε) + ε) := by
  obtain ⟨δ, hδ, hsmall⟩ := small_pair hm hj i f hf hc ε hε
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let D := SchwartzMap.seminorm ℝ 0 0 f ^ 2
  let l : Fin 2 → Fin (2 : ℕ+) := fun _ => i
  have ht := ((tendsto_const_nhds (x := contactConstant ⌈R⌉₊ D)).div_atTop
    tendsto_natCast_atTop_atTop).mul_const (wordSquare S l (tensor f f))
  have hu := ht.sqrt.const_mul 4
  rw [zero_mul, Real.sqrt_zero, mul_zero] at hu
  obtain ⟨s, hs, hgap⟩ := ((eventually_ge_atTop 16).and (hu.eventually_le_const hε)).exists
  have hs' : 0 < s := by omega
  let r := min ((s : ℝ)⁻¹ / 4) (δ / 6)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 4 * r ≤ (s : ℝ)⁻¹ := by linarith only [show r ≤ (s : ℝ)⁻¹ / 4 from min_le_left _ _]
  have hr₂ : 6 * r ≤ δ := by linarith only [show r ≤ δ / 6 from min_le_right _ _]
  obtain ⟨w⟩ := exists_window hf hc hr
  have hnear := w.near (fun x hx => (hR x hx).trans (Nat.le_ceil R)) hr₁ hf
  have hb := hj.contact_bound hs hnear l l (tensor f f)
  have hp (k) : 0 ≤ pairMoment μ i (w.cell k) f :=
    pair_nonneg hm hj i _ f (w.nonneg k) hf
  have hq (k) : pairMoment μ i (w.neighbors k) f ≤ ε :=
    hsmall _ (w.neighbors_nonneg k) (w.neighbors_le k)
      (fun x hx y hy => (w.neighbors_diameter k x hx y hy).trans hr₂)
  exact (w.cover hm i hn hz).trans (mul_le_mul_of_nonneg_left
    ((w.loss_le hm i ε hp hq).trans (add_le_add le_rfl (hb.trans hgap))) (by norm_num))

/-- If the cumulant vanishes on every compact separated product, the
collision part cannot sustain a strictly negative repeated test. -/
theorem exists_separated (hm : RepresentsMoments μ S) (hj : Reconstruction.Joint ν a S) (i : Fin 2)
    (hn : ∀ g, IsQuartet g → fourthCumulant μ (EuclideanSpace.single i 1) g ≤ 0)
    (h₀ : ∃ f : RealTest, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) < 0) :
    ∃ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) ∧
      Pairwise (fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) g ≠ 0 := by
  obtain ⟨f, hf, hc, hneg⟩ := exists_compact hm i h₀
  by_contra! hz
  have ht : Tendsto (fun ε : ℝ => 6 * (2 * (pairMoment μ i f f * ε) + ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using
      (((hid.const_mul (pairMoment μ i f f)).const_mul 2).add hid).const_mul 6
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h := ge_of_tendsto ht (hpos.mono fun ε hε =>
    compact_bound hm hj i hn hz f hf hc ε hε)
  exact (neg_pos.mpr hneg).not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Strict
