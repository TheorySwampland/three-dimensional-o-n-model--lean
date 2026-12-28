module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite

/-! Two applications of the weighted second moment remove the two
free labels. The inner lower bound is only needed between intact
sites, even if the original endpoints have lost all their mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY

variable {I E α : Type} {m M : ℝ}

theorem connect {K : I → I → ℝ} (hk : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x y, K x y = K y x) (hw : ∀ x y, Window.Weighted K x y)
    (hm : 0 < m) (hM : 0 < M) (S : Finset I)
    (hlo : ∀ x ∈ S, ∀ y ∈ S, m ≤ K x y)
    (hhi : ∀ y ∈ S, (∑ x ∈ S, K x y) ≤ M) (a b : I) :
    m * (∑ x ∈ S, K x a) * (∑ x ∈ S, K x b) ≤ 16 * M^2 * K a b := by
  have ha : 0 ≤ ∑ x ∈ S, K x a := Finset.sum_nonneg fun x _ => hk x a
  rcases ha.eq_or_lt with he|hp
  · rw [← he,mul_zero,zero_mul]
    exact mul_nonneg (by positivity) (hk a b)
  have hl (x : I) (hx : x ∈ S) : m * (∑ y ∈ S, K y a) / (4*M) ≤ K a x := by
    rw [div_le_iff₀' (by positivity),hs a x]
    exact (hw x a).cancel hk S hm hM.le (hlo x hx) hhi
  have ht := (hw a b).cancel hk S (by positivity) hM.le hl hhi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by ring)

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ}

theorem response_connect (hm : 0 < m) (hM : 0 < M) (S : Finset I)
    (hq : ∀ x ∈ S, q x = 1) (hlo : ∀ x ∈ S, ∀ y ∈ S, m ≤ response G q x y)
    (hhi : ∀ y ∈ S, (∑ x ∈ S, response G q x y) ≤ M) (a b : I) :
    m * (∑ x ∈ S, response G q a x) * (∑ x ∈ S, response G q b x) ≤
      16 * M^2 * response G q a b := by
  let K (x y : I) := fourier G.charge (G.weaken q) (evaluation x / evaluation y)
  have hw (x y : I) : Window.Weighted K x y := by
    have hK : K = Switch.background G (G.weaken q) 1 := by
      funext u v
      rw [Switch.background,one_mul,fourier_one,div_one]
    rw [hK]
    exact Window.finite_weighted G (G.weaken_nonneg q) 1 (by rw [fourier_one]; exact one_pos) x y
  have hk (x y : I) : 0 ≤ K x y := fourier_nonneg _ (G.weaken_nonneg q) _
  have hs (x y : I) : K x y = K y x := by
    unfold K
    rw [← Current.fourier_inv,inv_div]
  have he (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) : K x y = response G q x y := by
    rw [response,hq x hx,hq y hy,Real.sqrt_one,one_mul,one_mul]
  have hl (x : I) (hx : x ∈ S) (y : I) (hy : y ∈ S) : m ≤ K x y :=
    (hlo x hx y hy).trans_eq (he x hx y hy).symm
  have hu (y : I) (hy : y ∈ S) : (∑ x ∈ S, K x y) ≤ M :=
    (Finset.sum_congr rfl fun x hx => he x hx y hy).trans_le (hhi y hy)
  have hr (u : I) :
      (∑ x ∈ S, response G q u x) = Real.sqrt (q u) * ∑ x ∈ S, K x u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [response_comm G q u x,response,hq x hx,Real.sqrt_one,one_mul]
  rw [hr,hr,response]
  have ht := mul_le_mul_of_nonneg_left (connect hk hs hw hm hM S hl hu a b)
    (mul_nonneg (Real.sqrt_nonneg (q a)) (Real.sqrt_nonneg (q b)))
  dsimp only [K] at ht
  exact le_trans (le_of_eq (by ring)) (le_trans ht (le_of_eq (by ring)))

theorem product_connect (hm : 0 < m) (hM : 0 < M) (S : Finset α) (F : α → I)
    (hf : Set.InjOn F S) (hq : ∀ x ∈ S, q (F x) = 1)
    (hlo : ∀ x ∈ S, ∀ y ∈ S, m ≤ response G q (F x) (F y))
    (hhi : ∀ y ∈ S, (∑ x ∈ S, response G q (F x) (F y)) ≤ M) (a b : I) :
    m * product G q a b S F ≤ 16 * (M / S.card)^2 * response G q a b := by
  have hu (x : I) (hx : x ∈ S.image F) : q x = 1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hq y hy
  have hl (x : I) (hx : x ∈ S.image F) (y : I) (hy : y ∈ S.image F) :
      m ≤ response G q x y := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    exact hlo z hz w hw
  have hc (y : I) (hy : y ∈ S.image F) : (∑ x ∈ S.image F, response G q x y) ≤ M := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.sum_image hf]
    exact hhi z hz
  have ht := response_connect G hm hM _ hu hl hc a b
  rw [Finset.sum_image hf, Finset.sum_image hf] at ht
  rw [product_eq,div_mul_div_comm,← sq,← mul_div_assoc,← mul_assoc,div_pow,
    ← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
