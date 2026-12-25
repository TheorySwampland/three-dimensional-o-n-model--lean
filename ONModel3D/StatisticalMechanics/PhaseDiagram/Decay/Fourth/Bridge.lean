module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cost

/-! The connected four point function with one star on each side of a plane,
summable/double.md: its square is a shell energy times the sum of the shell
energy and the deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M : ℕ} {B : ℝ}

/-- One of three factors is small. -/
theorem product_le {a b c E G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : 0 ≤ G)
    (h : (a ≤ E ∧ b ≤ G ∧ c ≤ G) ∨ (b ≤ E ∧ a ≤ G ∧ c ≤ G) ∨ (c ≤ E ∧ a ≤ G ∧ b ≤ G)) :
    a * b * c ≤ E * G^2 := by
  have key {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : x ≤ E) (h2 : y ≤ G)
      (h3 : z ≤ G) : x * (y * z) ≤ E * G^2 := by
    rw [sq]
    exact mul_le_mul h1 (mul_le_mul h2 h3 hz hG) (mul_nonneg hy hz) (hx.trans h1)
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact (by ring : a*b*c = a*(b*c)).trans_le (key ha hb hc h1 h2 h3)
  · exact (by ring : a*b*c = b*(a*c)).trans_le (key hb ha hc h1 h2 h3)
  · exact (by ring : a*b*c = c*(a*b)).trans_le (key hc ha hb h1 h2 h3)

/-- The energy bound of a starred window at the scale `k`. -/
def Starred (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (m : ℤ)
    (k M : ℕ) (B : ℝ) (u : Site →₀ ℝ) : Prop :=
  green i ν u (reflect n m u) ≤ 729 * 2048^M * B^2 * 32^k * shell i j ν (k-M)

theorem inside_green {C : ℝ} (hC : ∀ k : ℕ, ∀ f g : Site →₀ ℝ, (∀ x, |f x| ≤ cube (2^k) x) →
      (∀ x, |g x| ≤ cube (2^k) x) → |green i ν f g| ≤ C * 32^k) (hB : 0 < B)
    {n : Normal} {m : ℤ} {k : ℕ} {u : Site →₀ ℝ} (hu : Inside n m k M B u) :
    green i ν u (reflect n m u) ≤ B^2 * C * 32^M * 32^k := by
  refine (le_abs_self _).trans ((green_cost hC hB hu.1 hu.2).trans_eq ?_)
  rw [pow_add]
  ring

theorem cross_bound (I : Input β i j ν) (M : ℕ) (hB : 0 < B) : ∃ Q, 0 ≤ Q ∧ ∀ k : ℕ, M + 2 ≤ k →
    ∀ (n : Normal) (m : ℤ) (f u v w : Site →₀ ℝ),
      ((Above n m f ∧ Below n m u ∧ Below n m v ∧ Below n m w) ∨
        (Below n m f ∧ Above n m u ∧ Above n m v ∧ Above n m w)) →
      Starred i j ν n m k M B f → Inside n m k M B u → Inside n m k M B v → Inside n m k M B w →
      (Starred i j ν n m k M B u ∨ Starred i j ν n m k M B v ∨ Starred i j ν n m k M B w) →
      |cross i j ν f u v w| ≤ Q * 1024^k * (Real.sqrt (shell i j ν (k-M)) *
        Real.sqrt (shell i j ν (k-M) + deficit i j ν (k+M))) := by
  obtain ⟨C1,hC1,hG⟩ := exists_green_bound I.state I.symmetric i
  obtain ⟨C,hC,h6⟩ := I.six
  let A : ℝ := 729 * 2048^M * B^2
  let G : ℝ := B^2 * C1 * 32^M
  let Q : ℝ := A * (2 * A * G^2 + C * G * B^4 * 1024^M)
  have hA : 0 ≤ A := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hQ : 0 ≤ Q := by positivity
  refine ⟨Real.sqrt Q,Real.sqrt_nonneg _,fun k hk n m f u v w hs sf hu hv hw hst => ?_⟩
  have he : 0 ≤ shell i j ν (k-M) := I.shell_nonneg (by omega)
  have hd : 0 ≤ deficit i j ν (k+M) := deficit_nonneg I.positive _
  let W : Site →₀ ℝ := B • cube (2^(k+M))
  have hW : 0 ≤ W := fun x => mul_nonneg hB.le (cube_nonneg _ x)
  have h := cross_sq_le I.reflection h6 hs hW hu.1 hv.1 hw.1 hu.2 hv.2 hw.2
  have side (x : Site →₀ ℝ) (hx : x = u ∨ x = v ∨ x = w) : 0 ≤ green i ν x (reflect n m x) := by
    refine green_reflect_nonneg I.reflection ?_
    rcases hs with ⟨_,h1,h2,h3⟩ | ⟨_,h1,h2,h3⟩ <;> rcases hx with rfl | rfl | rfl
    exacts [.inl h1,.inl h2,.inl h3,.inr h1,.inr h2,.inr h3]
  have pf : 0 ≤ green i ν f (reflect n m f) := green_reflect_nonneg I.reflection
    (hs.elim (fun h => .inr h.1) fun h => .inl h.1)
  have gu := inside_green (i := i) hG hB hu
  have gv := inside_green (i := i) hG hB hv
  have gw := inside_green (i := i) hG hB hw
  have h1 := product_le (E := A * 32^k * shell i j ν (k-M)) (G := G * 32^k)
    (side u (.inl rfl)) (side v (.inr (.inl rfl))) (side w (.inr (.inr rfl))) (by positivity) (by
      rcases hst with h0 | h0 | h0
      · exact .inl ⟨h0,gv,gw⟩
      · exact .inr (.inl ⟨h0,gu,gw⟩)
      · exact .inr (.inr ⟨h0,gu,gv⟩))
  have h2 : green i ν W W ≤ G * 32^k := by
    refine (le_abs_self _).trans ((green_cost hG hB (k := k+M) (fun x => ?_) fun x => ?_).trans_eq
      (by simp only [G]; rw [pow_add]; ring)) <;> exact (abs_of_nonneg (hW x)).le
  have h3 : form i j ν W W W W = B^4 * (1024^M * 1024^k * deficit i j ν (k+M)) := by
    have := form_smul (i := i) (j := j) (ν := ν)
    simp only [W]
    rw [form_smul,form_swap I.symmetric,form_smul,form_pair I.symmetric,form_smul,
      form_swap I.symmetric,form_smul,deficit,← pow_add,add_comm M]
    field_simp
  have h4 : 0 ≤ form i j ν W W W W := I.positive _ _ _ hW hW
  have h5 : cross i j ν f u v w ^ 2 ≤ Q * (1024^k)^2 * (shell i j ν (k-M) *
      (shell i j ν (k-M) + deficit i j ν (k+M))) := by
    refine h.trans ?_
    have h7 : C * green i ν W W * form i j ν W W W W ≤
        C * (G * 32^k) * (B^4 * (1024^M * 1024^k * deficit i j ν (k+M))) := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) h4
    refine (mul_le_mul sf (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two) h7)
      (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (side u (.inl rfl))
        (side v (.inr (.inl rfl)))) (side w (.inr (.inr rfl)))))
        (mul_nonneg (mul_nonneg hC (green_nonneg_of I hW)) h4)) (by positivity)).trans ?_
    have e : (1024:ℝ)^k = 32^k * 32^k := by rw [← mul_pow]; norm_num
    set s := shell i j ν (k-M)
    set t := deficit i j ν (k+M)
    have hz : 0 ≤ A * (32^k*32^k)^2 * (s * (2 * A * G^2 * t + C * G * B^4 * 1024^M * s)) := by
      positivity
    rw [e]
    simp only [Q]
    have : A * 32^k * s * (2 * (A * 32^k * s * (G * 32^k)^2) +
        C * (G * 32^k) * (B^4 * (1024^M * (32^k*32^k) * t))) +
        A * (32^k*32^k)^2 * (s * (2 * A * G^2 * t + C * G * B^4 * 1024^M * s)) =
        A * (2 * A * G^2 + C * G * B^4 * 1024^M) * (32^k*32^k)^2 * (s * (s + t)) := by ring
    linarith
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul he]
  refine (Real.sqrt_le_sqrt h5).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hQ,Real.sqrt_sq (by positivity)]
where
  green_nonneg_of (I : Input β i j ν) {W : Site →₀ ℝ} (hW : 0 ≤ W) : 0 ≤ green i ν W W :=
    Cone.green_nonneg I.state I.ne hW hW

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
