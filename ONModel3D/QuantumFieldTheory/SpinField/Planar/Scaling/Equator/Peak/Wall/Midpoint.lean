module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Profile

/-! # A two-reading test for uniform peak width

A single radial Cauchy test about the unit plane suffices on each
limiting sequence of true peaks. The displacement of the test is
fixed before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory Real Curvature
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F : Set Z}

/-- The physical midpoint test. The other two readings are at inverse
radii up to a common shift. The constant and the shift compare a plane
mirror with the radial norm and do not depend on the peak or its rate. -/
def Balanced (μ : ProbabilityMeasure (SpinConfiguration 2))
    (T : Template (signal V)) (Y : ℝ → Z) (F : Set Z) (t₀ β : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∃ e ≥ (0:ℝ), ∀ ν ∈ Ioc (0:ℝ) 1, ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    (∀ i, exponential (signal V) t₀ ν (s i) ≤ 2 * signal V (s i)) →
    (∀ i, error β (s i) ≤ signal V (s i)) →
    ∀ P ∈ F, Tendsto (Y ∘ s) atTop (𝓝 P) →
    ∀ y : ℝ, ∃ᶠ i in atTop,
      Shell.mirror μ (T.X (s i)) (terminal (s i)) ^ 2 ≤
        A * Shell.mirror μ (T.X (s i)) (terminal (s i + y)) *
          Shell.mirror μ (T.X (s i)) (terminal (s i - y - e))

private theorem product_price {A x y d : ℝ} (hA : 0 < A) (h : |x-y| ≤ 1) (c : ℝ) :
    A * (c * exp (-(4*x))) * (c * exp (-(4*(-(y + 2*d + 1))))) ≤
      A * c^2 * exp (8*d+8) := by
  rw [mul_assoc,mul_mul_mul_comm, ← exp_add, ← mul_assoc, ← sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [(abs_le.mp h).1])

private theorem far (hν : ν ∈ Ioc (0:ℝ) 1) {u : ℝ}
    (hu : |u| ≤ 2 * (width ν:ℝ)) {d : ℝ} (hd : 0 ≤ d) :
    ν * |u+2*d+1| ≤ 5 + 2*d := by
  have h := (width_bounds hν.1 hν.2).2
  have hb : |u+2*d+1| ≤ 2 * (width ν:ℝ) + 2*d+1 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one]
    refine add_le_add ?_ le_rfl
    exact (abs_add_le ..).trans (add_le_add hu (by rw [abs_of_nonneg (by positivity)]))
  linarith only [mul_le_mul_of_nonneg_left hb hν.1.le,h,
    mul_le_of_le_one_left hd hν.2,hν.2]

private theorem recover {A a b c P D G m M N : ℝ} (hA : 0 < A)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hP : 0 < P) (hD : 0 < D)
    (hm : c * a ≤ m) (hN : 0 ≤ N) (h : m^2 ≤ A*M*N)
    {x y e : ℝ} (he : 0 < e) (hx : 0 < x) (_hy : 0 < y)
    (hp : A*x*y ≤ D) (hs : M ≤ x * (b+e)) (ht : N ≤ y * (P*a))
    (hg : e ≤ G * a) (hg' : 2 * D * P * G = c^2) :
    G * a ≤ b := by
  apply le_of_mul_le_mul_left _ (show 0 < D * P * a by positivity)
  have hh := (pow_le_pow_left₀ (by positivity) hm 2).trans h
  have hl : (c*a)^2 ≤ D * P * a * (b+e) := by
    refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs hA.le) ht
      hN (by positivity)).trans ?_)
    exact (show _ = (A*x*y) * (P*a*(b+e)) from by ring).le.trans
      ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by ring))
  rw [mul_pow, ← hg'] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ D * P * a)]

theorem Table.width_of_balance (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hβ : 0 < β) (hβξ : β < ξ)
    {L : Set Z} (d : Gauge F) (hY : Trajectory Y L)
    (hp : Balanced μ T Y F t₀ β) :
    ∃ G > (0:ℝ), ∀ ν ∈ Ioc (0:ℝ) 1, ∃ U : Set Z, IsOpen U ∧ F ⊆ U ∧
      ∃ T' : ℝ, ∀ l r : ℝ, T' ≤ l → (∀ s ∈ Icc l r, Y s ∈ U) →
        Width (signal V) t₀ β ν l r G := by
  obtain ⟨c,hc',hpeak⟩ := h.peak_unit hμ hc hβ hβξ
  obtain ⟨C,hC,hshift⟩ := h.shift hμ hc
  obtain ⟨A,hA,e₀,he₀,hp⟩ := hp
  have hlog : 0 < log (16:ℝ) := log_pos (by norm_num)
  let δ := log 16 + e₀/2
  have hd : 0 < δ := by unfold δ; positivity
  let D := A * C^2 * exp (8*δ+8)
  let P := 2 * exp (5+2*δ) + 1
  have hD : 0 < D := by unfold D; positivity
  have hP : 0 < P := by unfold P; positivity
  let G := c^2 / (2*D*P)
  have hG : 0 < G := by unfold G; positivity
  have hG' : 2 * D * P * G = c^2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨G,hG,?_⟩
  intro ν hν
  let valid (z : ℝ × ℝ) := exponential (signal V) t₀ ν z.1 ≤ 2 * signal V z.1 ∧
    error β z.1 ≤ signal V z.1 ∧ |z.2 - z.1| ≤ 2 * (width ν : ℝ)
  let good (z : ℝ × ℝ) := G * signal V z.1 ≤ signal V z.2
  have hf : ∀ z : ℕ → ℝ × ℝ, (∀ i, valid (z i)) →
      Tendsto (Prod.fst ∘ z) atTop atTop → ∀ p ∈ F,
      Tendsto (Y ∘ (Prod.fst ∘ z)) atTop (𝓝 p) → ∃ i, good (z i) := by
    intro z hz hs p hF hlim
    let s := Prod.fst ∘ z
    let t := Prod.snd ∘ z
    have ht (i : ℕ) : t i - s i ∈ Icc (-(2 * (width ν:ℝ))) (2 * width ν) :=
      abs_le.mp (hz i).2.2
    obtain ⟨u,hu,k,hk,hk'⟩ := isCompact_Icc.tendsto_subseq ht
    let a := s ∘ k
    let b := t ∘ k
    have ha : Tendsto a atTop atTop := hs.comp hk.tendsto_atTop
    have hu' : Tendsto (fun i => b i - a i) atTop (𝓝 u) := hk'
    have hpe (i : ℕ) : error β (a i) ≤ signal V (a i) := (hz _).2.1
    have hpk (i : ℕ) : exponential (signal V) t₀ ν (a i) ≤ 2 * signal V (a i) := (hz _).1
    obtain ⟨γ,hγ,hγ'⟩ := exists_between hβξ
    let q := u+2*δ+1
    have hpair := hp ν hν a ha hpk hpe p hF (hlim.comp hk.tendsto_atTop) (u + (log 16+1))
    have hfrac := error_fraction ha hβ hpe hγ
    obtain ⟨i,hpair',h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hpair.and_eventually
      ((ha.eventually hpeak).and ((ha.eventually (hshift _ γ (hβ.trans hγ) hγ')).and
        ((ha.eventually (hshift |q| β hβ hβξ)).and ((ha.eventually_ge_atTop (t₀+q)).and
         ((hfrac.eventually_lt_const hG).and
          (hu'.eventually (Metric.ball_mem_nhds _ one_pos)))))))).exists
    rw [Real.dist_eq] at h₆
    have h₇ : b i + log 16 ≤ a i + (u + (log 16+1)) := by
      linarith only [(abs_lt.mp h₆).2]
    have hnow := h₂ (b i) (hz (k i)).2.2 _ h₇
    have hthen := h₃ (a i - q) (by rw [sub_sub_cancel_left,abs_neg])
      (a i - (u + (log 16+1)) - e₀) (by unfold q δ; linarith)
    rw [sub_sub_cancel_left] at hthen
    have ha' := (Speed.error_pos _ _).trans_le (hpe i)
    have hprice := (Speed.le_exponential hν.1.le (b := signal V)
      (fun _ _ => signal_nonneg ..) h.cap (a i) (by linarith only [h₄] : t₀ ≤ a i-q)).trans (hpk i)
    rw [sub_sub_cancel_left,abs_neg,neg_mul,exp_neg,← div_eq_inv_mul,
      div_le_iff₀ (exp_pos _)] at hprice
    have hcost : signal V (a i-q) + error β (a i) ≤ P * signal V (a i) := by
      have he := exp_le_exp.mpr (far hν (abs_le.mpr hu) hd.le)
      unfold P
      linarith only [hprice,hpe i,mul_le_mul_of_nonneg_right he ha'.le]
    have hl := (le_div_iff₀ ha').mp (h₁ _ hν.1 hν.2 (hpk i) (hpe i))
    refine ⟨k i,recover hA ha' (signal_nonneg V (b i)) hc' hP hD hl
      (Shell.mirror_nonneg ..) hpair'
      (Speed.error_pos γ _) (by positivity) (by positivity)
      (product_price hA h₆.le C) hnow ?_ ((div_lt_iff₀ ha').mp h₅).le hG'⟩
    exact hthen.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  obtain ⟨U,hU,hF,T',η,hη,hgood⟩ := d.uniform hY Prod.fst Prod.fst (fun _ => 0)
    valid good (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun z hz hs _ _ hp hy => hf z hz hs _ hp hy)
  exact ⟨U,hU,hF,T',fun _ _ hl hu s hs hh he t ht =>
    hgood (s,t) ⟨hh,he,ht⟩ (hl.trans hs.1) hη.le (hu s hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
