module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel

/-! The contraction of two windows by the ordinary two-point function. Across a
gap it has the size of the full box, and it is negligible when one window is the
Laplacian of a test function, tensor/apply.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ → ℕ}
  {φ : Space → ℝ} {k : Fin 3} {e : ℤ} {c : ℝ} {L : ℕ}

/-- The contraction of two windows. -/
def pairing (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (f g : Site → ℝ) : ℝ := ∑ u ∈ B, ∑ x ∈ B, f u * g x * charge i j 1 ν (x - u)

/-- The four-point function of windows is the cumulant plus the two contractions. -/
theorem four_split (B : Finset Site) (f g h l : Site → ℝ) :
    (∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B, f u * g v * h x * l y * table i j ν {u,v} {x,y}) =
      (∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B, f u * g v * h x * l y * cumulant i j ν u v x y) +
        (pairing i j ν B f h * pairing i j ν B g l + pairing i j ν B f l * pairing i j ν B g h) := by
  have h1 : pairing i j ν B f h * pairing i j ν B g l = ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      f u * g v * h x * l y * (charge i j 1 ν (x - u) * charge i j 1 ν (y - v)) := by
    simp only [pairing,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h2 : pairing i j ν B f l * pairing i j ν B g h = ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      f u * g v * h x * l y * (charge i j 1 ν (y - u) * charge i j 1 ν (x - v)) := by
    simp only [pairing,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1,h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [cumulant]
  ring

/-- The cumulant bound for windows of any fixed height. -/
theorem wick_small (hW : IsWick i j ν R) (L : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f g h l : Site → ℝ,
      (∀ x, |f x| ≤ K) → (∀ x, |g x| ≤ K) → (∀ x, |h x| ≤ K) → (∀ x, |l x| ≤ K) →
      |∑ u ∈ box (L * R n), ∑ v ∈ box (L * R n), ∑ x ∈ box (L * R n), ∑ y ∈ box (L * R n),
        f u * g v * h x * l y * cumulant i j ν u v x y| ≤
          ε * ((R n)^6 * axial i j ν (R n))^2 := by
  filter_upwards [hW L (ε / K ^ 4) (by positivity)] with n hn f g h l hf hg hh hl
  have hs (f : Site → ℝ) (hf : ∀ x, |f x| ≤ K) (x : Site) : |f x / K| ≤ 1 := by
    rw [abs_div,abs_of_pos hK,div_le_one hK]
    exact hf x
  have h1 := hn _ _ _ _ (hs f hf) (hs g hg) (hs h hh) (hs l hl)
  have h2 : (∑ u ∈ box (L * R n), ∑ v ∈ box (L * R n), ∑ x ∈ box (L * R n), ∑ y ∈ box (L * R n),
      f u * g v * h x * l y * cumulant i j ν u v x y) = K ^ 4 *
      ∑ u ∈ box (L * R n), ∑ v ∈ box (L * R n), ∑ x ∈ box (L * R n), ∑ y ∈ box (L * R n),
        f u / K * (g v / K) * (h x / K) * (l y / K) * cumulant i j ν u v x y := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    field_simp
  rw [h2,abs_mul,abs_of_pos (by positivity : 0 < K ^ 4)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

theorem pairing_small (p : Profile i j ν) (hK : IsNewtonian i j ν R) (hR : Tendsto R atTop atTop)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) (he : e = 1 ∨ e = -1)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) (hc0 : 0 < c) {K ε : ℝ} (hK0 : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ K) → (∀ x, g x ≠ 0 → e * x k ≤ 0) →
      |pairing i j ν (box (L * R n)) (fun x => laplacian φ (point (R n) x)) g| ≤
        ε * ((R n)^6 * axial i j ν (R n)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let δ : ℝ := ε / ((K + 1) * (27 * L ^ 3))
  have hδ : 0 < δ := by positivity
  filter_upwards [row_small p hK hR hφ hc hL hs he hk hc0 hδ,hR.eventually_ge_atTop 1]
    with n h1 hn g hg hgs
  set r := R n
  have ha : 0 < axial i j ν r := p.pos _
  have hterm (x : Site) (hx : x ∈ box (L * r)) :
      |∑ u ∈ box (L * r), laplacian φ (point r u) * g x * charge i j 1 ν (x - u)| ≤
        (K + 1) * (δ * (r ^ 3 * axial i j ν r)) := by
    by_cases h0 : g x = 0
    · simp only [h0,mul_zero,zero_mul,Finset.sum_const_zero,abs_zero]
      positivity
    · have h2 := h1 x hx (by rw [zero_mul]; exact_mod_cast hgs x h0)
      rw [show (∑ u ∈ box (L * r), laplacian φ (point r u) * g x * charge i j 1 ν (x - u)) =
        g x * ∑ u ∈ box (L * r), laplacian φ (point r u) * charge i j 1 ν (x - u) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,abs_mul]
      exact mul_le_mul ((hg x).trans (by linarith)) h2 (abs_nonneg _) (by linarith)
  rw [pairing,Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc _ ≤ 27 * L ^ 3 * (r:ℝ) ^ 3 * ((K + 1) * (δ * (r ^ 3 * axial i j ν r))) := by
        gcongr
        exact card_box_le hL hn
    _ = _ := by
      unfold δ
      field_simp

theorem pairing_bounded (p : Profile i j ν) (hK : IsNewtonian i j ν R)
    (hR : Tendsto R atTop atTop) (hL : 1 ≤ L) (he : e = 1 ∨ e = -1) (hc : 0 < c) (k : Fin 3)
    {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ f g : Site → ℝ, (∀ x, |f x| ≤ K) → (∀ x, |g x| ≤ K) →
      (∀ x, f x ≠ 0 → c * R n ≤ e * x k) → (∀ x, g x ≠ 0 → e * x k ≤ 0) →
        |pairing i j ν (box (L * R n)) f g| ≤ A * ((R n)^6 * axial i j ν (R n)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  refine ⟨(27 * L ^ 3) ^ 2 * (K * K * (c⁻¹ + 1)),by positivity,?_⟩
  filter_upwards [charge_bound hK p hc (4 * L),hR.eventually_ge_atTop 1] with n h1 hn f g hf hg hfs hgs
  set r := R n
  have ha : 0 < axial i j ν r := p.pos _
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  have hterm (u : Site) (hu : u ∈ box (L * r)) (x : Site) (hx : x ∈ box (L * r)) :
      |f u * g x * charge i j 1 ν (x - u)| ≤ K * K * ((c⁻¹ + 1) * axial i j ν r) := by
    by_cases h0 : f u = 0
    · rw [h0,zero_mul,zero_mul,abs_zero]
      positivity
    by_cases h2 : g x = 0
    · rw [h2,mul_zero,zero_mul,abs_zero]
      positivity
    have h3 : c ≤ ‖point r (x - u)‖ := by
      refine le_trans ?_ (abs_apply_le _ k)
      have h4 := hfs u h0
      have h5 : (e:ℝ) * x k ≤ 0 := by exact_mod_cast hgs x h2
      rw [point_apply,abs_div,Nat.abs_cast,le_div_iff₀ hr]
      push_cast [Pi.sub_apply]
      rcases he with rfl | rfl
      · push_cast at h4 h5
        exact le_trans (by linarith) (neg_le_abs _)
      · push_cast at h4 h5
        exact le_trans (by linarith) (le_abs_self _)
    have h4 : ‖point r (x - u)‖ ≤ 4 * L := by
      rw [point_sub]
      linarith [norm_sub_le (point r x) (point r u),norm_point_le hn hx,norm_point_le hn hu]
    have h5 : 0 ≤ charge i j 1 ν (x - u) := p.one u x ▸ p.nonneg _ _
    rw [abs_mul,abs_mul,abs_of_nonneg h5]
    gcongr
    · exact hf u
    · exact hg x
    · exact h1 _ h3 h4
  rw [pairing]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u hu =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hterm u hu))).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hcard := card_box_le hL hn
  calc _ ≤ 27 * L ^ 3 * (r:ℝ) ^ 3 * (27 * L ^ 3 * (r:ℝ) ^ 3 *
        (K * K * ((c⁻¹ + 1) * axial i j ν r))) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
