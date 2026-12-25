module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Twin

/-! The reflected norm of a pair of orthogonal components with one Laplacian,
at a distance of the order of its radius, summable/double.md section 两个小对. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory ProbabilityTheory
open Infrared (scalarLaplace)
open Radial (rad)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Cap)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : Normal} {m : ℤ} {r t : ℕ}

theorem star_scaled (I : Input β i j ν) (hn : IsFace n) (ht : 3 ≤ t) {A b : ℝ} (hb : 0 < b)
    {P : Site →₀ ℝ} (hP : ∀ x, |P x| ≤ b * cube r x) (hr : ∀ x, |reflect n m P x| ≤ b * cube r x)
    (hd : Below n (m-t) P ∨ Above n (m+t) P) :
    green i ν (A • scalarLaplace P) (reflect n m (A • scalarLaplace P)) ≤
      A^2 * b^2 * ((2*r+1)^6 * inserted i j ν (axis t)) := by
  have hc (u : Site →₀ ℝ) (hu : ∀ x, |u x| ≤ b * cube r x) (x : Site) :
      |(b⁻¹ • u) x| ≤ cube r x := by
    rw [Finsupp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
    exact hu x
  have hs : (b⁻¹ • P).support ⊆ P.support := Finsupp.support_smul
  have h := star_le I.state (i := i) (j := j) hn ht (hc P hP) (m := m)
    (by rw [reflect_smul]; exact hc _ hr)
    (hd.imp (fun h x hx => h x (hs hx)) fun h x hx => h x (hs hx))
  have hl : scalarLaplace (b⁻¹ • P) = b⁻¹ • scalarLaplace P := by
    ext x
    rw [sum_neighbour]
    simp only [Finsupp.smul_apply]
    rw [sum_neighbour]
    simp only [smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [hl,reflect_smul,green_smul,green_smul_right] at h
  rw [reflect_smul,green_smul,green_smul_right]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A^2 * b^2)
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- The value of the bound at the radius `2 ^ q`. -/
def capCost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) (s : Shape)
    (q : ℕ) : ℝ :=
  s.factor^2 * (s.amplitude^2 * s.potential^2 * (729 * 64^(q+3) * inserted i j ν (axis (2^q))) *
    (s.plain^2 * (C * 32^(q+3))) + 3 * (s.star^2 * s.plain^2 * (1024^(q+3) * deficit i j ν (q+3))))

theorem twin_cap (I : Input β i j ν) {C : ℝ} (hC : ∀ k : ℕ, ∀ f g : Site →₀ ℝ,
      (∀ x, |f x| ≤ cube (2^k) x) → (∀ x, |g x| ≤ cube (2^k) x) → |green i ν f g| ≤ C * 32^k)
    {s : Shape} {q : ℕ} (hq : 3 ≤ q) (hr : s.radius ≤ 2^q+1) (hp : 0 < s.potential)
    (hs : 0 ≤ s.star) (hw : 0 < s.plain) :
    Cap ν.toMeasure (Twin i j s) (2^(q+2)) (capCost i j ν C s q) := by
  rintro a F ⟨P,w,hf,hF⟩
  let n : Normal := .axis a
  let m : ℤ := ((2^(q+2) : ℕ) : ℤ)
  let W := cube (2^(q+3))
  have h8 : 8 ≤ 2^q := (by norm_num : 8 ≤ 2^3).trans (Nat.pow_le_pow_right two_pos hq)
  have e2 : 2^(q+2) = 4 * 2^q := by rw [pow_add]; ring
  have e3 : 2^(q+3) = 8 * 2^q := by rw [pow_add]; ring
  have hm : m = 4 * ((2^q : ℕ) : ℤ) := by simp only [m,e2]; push_cast; ring
  let u := s.amplitude • scalarLaplace P
  have rad_le {v : Site →₀ ℝ} {R : ℕ} (hv : ∀ y ∈ v.support, dist y 0 ≤ R) :
      ∀ y ∈ v.support, rad y ≤ R := fun y hy => by
    rw [Radial.rad_le_iff]
    intro l
    have := (dist_le_pi_dist y 0 l).trans (hv y hy)
    rw [Int.dist_eq,Pi.zero_apply,Int.cast_zero,sub_zero] at this
    have h2 : |y l| ≤ (R:ℤ) := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at h2
    omega
  have rP := rad_le hf.near
  have rw' := rad_le hf.near'
  have ru := rad_le hf.starred
  have box_of {v : Site →₀ ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : ∀ y ∈ v.support, rad y ≤ 2^q+2)
      (hb : ∀ y, |v y| ≤ c) : (∀ y, |v y| ≤ c * W y) ∧ ∀ y, |reflect n m v y| ≤ c * W y := by
    have key (y z : Site) (hz : v z ≠ 0 → rad y ≤ 2^(q+3)) : |v z| ≤ c * W y := by
      by_cases h : v z = 0
      · rw [h,abs_zero]
        exact mul_nonneg hc (cube_nonneg _ y)
      · rw [show W y = 1 by rw [cube_apply,ite_eq_left (Radial.mem_box_iff.mpr (hz h))],mul_one]
        exact hb z
    refine ⟨fun y => key y y fun h => (hv y (Finsupp.mem_support_iff.mpr h)).trans (by omega),
      fun y => ?_⟩
    rw [reflect_apply]
    refine key y _ fun h => ?_
    have h1 := hv _ (Finsupp.mem_support_iff.mpr h)
    have h2 := rad_mirror_le n m (n.mirror m y)
    rw [n.mirror_involutive m y,abs_of_nonneg (by positivity : 0 ≤ m),hm] at h2
    rw [hm] at h1
    omega
  have bP := box_of hp.le (fun y hy => (rP y hy).trans (by omega)) hf.low
  have bw := box_of hw.le (fun y hy => (rw' y hy).trans (by omega)) hf.high
  have bu := box_of hs (fun y hy => (ru y hy).trans (by omega)) hf.mid
  have below {v : Site →₀ ℝ} {R : ℕ} (hv : ∀ y ∈ v.support, rad y ≤ R) (t : ℕ)
      (h : 2*R + t ≤ 2^(q+2)) : Below n (m-t) v := fun y hy => by
    have h1 := (abs_le.mp (ht_le_rad n y)).2
    have h2 := hv y hy
    simp only [m]
    omega
  have sP : Below n (m-(2^q:ℕ)) P := below rP _ (by omega)
  have sw : Below n m w := by simpa using below rw' 0 (by omega)
  have su : Below n m u := by simpa using below ru 0 (by omega)
  have g1 := star_scaled I (IsFace.axis a) (by omega : 3 ≤ 2^q) (A := s.amplitude) hp bP.1 bP.2
    (.inl sP)
  have g2 := (le_abs_self _).trans (green_cost (i := i) hC hw bw.1 bw.2)
  have p1 : 0 ≤ green i ν u (reflect n m u) := green_reflect_nonneg I.reflection (.inl su)
  have p2 : 0 ≤ green i ν w (reflect n m w) := green_reflect_nonneg I.reflection (.inl sw)
  have hK : 0 ≤ inserted i j ν (axis (2^q)) :=
    (Energy.base I.state i j).inserted.axis_nonneg (by omega)
  have g3 : (2 * ((2^(q+3) : ℕ) : ℝ) + 1)^6 ≤ 729 * 64^(q+3) := by
    have h1 : (1:ℝ) ≤ 2^(q+3) := one_le_pow₀ one_le_two
    push_cast
    calc _ ≤ (3 * (2:ℝ)^(q+3))^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm (q+3),pow_mul]; norm_num
  have g4 : green i ν u (reflect n m u) ≤ s.amplitude^2 * s.potential^2 *
      (729 * 64^(q+3) * inserted i j ν (axis (2^q))) :=
    g1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g3 hK) (by positivity))
  have g5 := mul_le_mul g4 g2 p2 (p1.trans g4)
  have hc : |cross i j ν u (reflect n m u) w (reflect n m w)| ≤
      3 * (s.star^2 * s.plain^2 * (1024^(q+3) * deficit i j ν (q+3))) := by
    have hd : 1024^(q+3) * deficit i j ν (q+3) = form i j ν W W W W := by
      rw [deficit,mul_div_cancel₀ _ (by positivity)]
    rw [hd,cross_eq]
    have f1 := form_le I.symmetric I.positive hs hw.le hs hw.le bu.1 bw.1 bu.2 bw.2
    have f2 := form_le I.symmetric I.positive hs hw.le hs hw.le bu.1 bw.2 bu.2 bw.1
    have f3 := form_le I.symmetric I.positive hs hs hw.le hw.le bu.1 bu.2 bw.1 bw.2
    have t1 := abs_add_le (form i j ν u w (reflect n m u) (reflect n m w))
      (form i j ν u (reflect n m w) (reflect n m u) w)
    have t2 := abs_sub (form i j ν u w (reflect n m u) (reflect n m w) +
      form i j ν u (reflect n m w) (reflect n m u) w) (form i j ν u (reflect n m u) w (reflect n m w))
    linarith
  have hcont : Continuous F := by
    rcases hF with rfl | rfl <;>
      exact continuous_const.mul ((continuous_field _ _).mul (continuous_field _ _))
  have hp' := n.mirror_preserving I.reflection m
  have hG : Continuous fun σ : SpinConfiguration N => F (σ ∘ n.mirror m) :=
    hcont.comp (continuous_pi fun x => continuous_apply _)
  have hmean : (∫ σ, F (σ ∘ n.mirror m) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
    have := integral_map (f := F) hp'.aemeasurable hcont.aestronglyMeasurable
    rw [hp'.map_eq] at this
    exact this.symm
  have hcov : n.reflectedCov ν.toMeasure m F ≤ ∫ σ, F σ * F (σ ∘ n.mirror m) ∂ν.toMeasure := by
    change covariance F (fun σ => F (σ ∘ n.mirror m)) ν.toMeasure ≤ _
    rw [covariance_eq_sub (hcont.memLp_of_hasCompactSupport (.of_compactSpace _))
      (hG.memLp_of_hasCompactSupport (.of_compactSpace _)),hmean]
    exact sub_le_self _ (mul_self_nonneg _)
  have hint : (∫ σ, F σ * F (σ ∘ n.mirror m) ∂ν.toMeasure) = s.factor^2 *
      (green i ν u (reflect n m u) * green i ν w (reflect n m w) -
        cross i j ν u (reflect n m u) w (reflect n m w)) := by
    have e (a b : Fin N) (x y : Site →₀ ℝ) : (∫ σ, s.factor * (field a x σ * field b y σ) *
        (s.factor * (field a (reflect n m x) σ * field b (reflect n m y) σ)) ∂ν.toMeasure) =
        s.factor^2 * (green a ν x (reflect n m x) * green a ν y (reflect n m y) -
          cross a b ν x (reflect n m x) y (reflect n m y)) := by
      rw [cross,sub_sub_cancel,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      ring
    rcases hF with rfl | rfl
    · simp only [field_reflect]
      exact e i j u w
    · simp only [field_reflect]
      rw [e i j w u,cross_pair I.symmetric w,mul_comm (green i ν w _)]
  refine hcov.trans ?_
  rw [hint,capCost]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have := neg_le_of_abs_le hc
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
