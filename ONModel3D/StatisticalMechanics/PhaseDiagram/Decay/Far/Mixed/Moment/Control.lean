module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Binomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Row

/-! The moment bound of a smoothed field. Sum the two responses of each identical
pair together. The averaged square costs a constant independent of the smoothing
width. This keeps a common radius of convergence for the trigonometric test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (spread spread_cons windowed_re continuous_spread two)
open Constant (mild spread_left continuous_mild)

variable {B : Finset Site} {v : Site → ℝ} {f : Site → Window} {U W : Window}
  {P M : Multiset Window}

variable {K : ℝ}

/-- The costs of an opposite window against one magnetic leg and one averaged pair. -/
structure Control (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (U : Window) (K : ℝ)
    (g : Window) : Prop where
  nonneg : 0 ≤ g
  one : two i j ν U g ≤ K
  pair : ∑ x ∈ B, v x * two i j ν (f x) g ^ 2 ≤ K ^ 2

theorem two_sum (U : Window) (S : Multiset Window) :
    two i j ν U S.sum = (S.map fun g => two i j ν U g).sum := by
  simpa only [two, Multiset.cons_zero] using slot_sum (i := i) (j := j) (ν := ν) {U} 0 S

theorem control_sum (hv : ∀ x ∈ B, 0 ≤ v x) {d : ℕ} (hd : M.card = d)
    (hM : ∀ g ∈ M, Control i j ν B v f U K g) :
    Control i j ν B v f U (d * K) M.sum := by
  obtain ⟨g, rfl⟩ := Settle.exists_family hd
  have hc (l : Fin d) := hM (g l) (Multiset.mem_map_of_mem g (mem_univ l))
  have he (u : Window) : two i j ν u (univ.val.map g).sum = ∑ l, two i j ν u (g l) := by
    rw [two_sum, Multiset.map_map]; rfl
  refine ⟨Multiset.sum_nonneg fun w hw => (hM w hw).nonneg, ?_, ?_⟩
  · rw [he]
    simpa using (sum_le_card_nsmul univ (fun l => two i j ν U (g l)) K fun l _ => (hc l).one)
  · have h1 (x : Site) : two i j ν (f x) (univ.val.map g).sum ^ 2 ≤
        d * ∑ l, two i j ν (f x) (g l) ^ 2 := by
      rw [he]
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1 : ℝ))
        (fun l => two i j ν (f x) (g l))
    calc _ ≤ ∑ x ∈ B, v x * (d * ∑ l, two i j ν (f x) (g l) ^ 2) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h1 x) (hv x hx)
      _ = d * ∑ l, ∑ x ∈ B, v x * two i j ν (f x) (g l) ^ 2 := by
          rw [sum_comm (s := univ), mul_sum]
          exact sum_congr rfl fun x _ => by rw [← mul_sum, mul_left_comm]
      _ ≤ d * (d * K ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          simpa using sum_le_card_nsmul univ
            (fun l => ∑ x ∈ B, v x * two i j ν (f x) (g l) ^ 2) (K ^ 2) fun l _ => (hc l).pair
      _ = _ := by ring

/-- With no negative marks, use the sum of all the negative windows as the source. -/
theorem unmarked_le (h : BoundaryState β ν) (hij : i ≠ j) (hv : ∀ x ∈ B, 0 ≤ v x)
    (hf : ∀ x ∈ B, 0 ≤ f x) (hM : ∀ g ∈ M, 0 ≤ g) {L : ℝ}
    (hp : ∑ x ∈ B, v x * two i j ν (f x) M.sum ^ 2 ≤ L) (p : ℕ)
    (hP : ∀ g ∈ P, 0 ≤ g) (hd : P.card + 2 * p = M.card) :
    entry i j ν B v f P M p 0 ≤ L ^ p * (P.map fun g => two i j ν g M.sum).prod := by
  have hL : 0 ≤ L := le_trans (sum_nonneg fun x hx => mul_nonneg (hv x hx) (sq_nonneg _)) hp
  induction p generalizing P with
  | zero =>
    rw [entry_zero, pow_zero, one_mul]
    exact response_product h hij hP hM (by simpa using hd)
  | succ p ih =>
    set A := (P.map fun g => two i j ν g M.sum).prod
    have hA : 0 ≤ A := by
      refine Multiset.prod_nonneg fun z hz => ?_
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hz
      exact Duration.windowed_nonneg h hij (by simpa using hP g hg)
        (by simpa using Multiset.sum_nonneg hM)
    rw [entry_left, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ L ^ p * A))
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    have h1 := ih (P := f x ::ₘ f x ::ₘ P) (by simpa [hf x hx] using hP) (by simp; omega)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at h1
    exact (mul_le_mul_of_nonneg_left h1 (hv x hx)).trans_eq (by simp only [A]; ring)

/-- Sum out all negative marks, then the positive ones. -/
theorem entry_le (h : BoundaryState β ν) (hij : i ≠ j) (hv : ∀ x ∈ B, 0 ≤ v x)
    (h1 : ∑ x ∈ B, v x = 1) (hf : ∀ x ∈ B, Control i j ν B v f U K (f x)) (hU : 0 ≤ U)
    {k d p n : ℕ} (hd : k + 2 * p = d)
    (hM : ∀ g ∈ M, Control i j ν B v f U K g) (hc : M.card + 2 * n = d) :
    entry i j ν B v f (Multiset.replicate k U) M p n ≤ (d * K) ^ d := by
  induction n generalizing M with
  | zero =>
    have hC := control_sum hv (show M.card = d by simpa using hc) hM
    have h2 := unmarked_le h hij hv (fun x hx => (hf x hx).nonneg) (fun g hg => (hM g hg).nonneg)
      hC.pair p (P := Multiset.replicate k U)
      (fun g hg => Multiset.eq_of_mem_replicate hg ▸ hU) (by rw [Multiset.card_replicate]; omega)
    rw [Multiset.map_replicate, Multiset.prod_replicate] at h2
    refine h2.trans ?_
    have hn : 0 ≤ two i j ν U M.sum := Duration.windowed_nonneg h hij (by simpa using hU)
      (by simpa using hC.nonneg)
    calc _ ≤ ((d * K) ^ 2) ^ p * (d * K) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hC.one k) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, add_comm, hd]
  | succ n ih =>
    rw [entry_right]
    calc _ ≤ ∑ x ∈ B, v x * (d * K) ^ d := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (ih (M := f x ::ₘ f x ::ₘ M) (by simpa [hf x hx] using hM) (by simp; omega)) (hv x hx)
      _ = _ := by rw [← sum_mul, h1, one_mul]

theorem weigh_standard (h : BoundaryState β ν) (hij : i ≠ j) (hv : ∀ x ∈ B, 0 ≤ v x)
    (h1 : ∑ x ∈ B, v x = 1) (hf : ∀ x ∈ B, Control i j ν B v f U K (f x))
    (hU : Control i j ν B v f U K U) (hW : Control i j ν B v f U K W) (k l : ℕ) :
    |weigh i j ν U W k (fun σ => mild i j B v f σ ^ (2 * l + 2))| ≤
      ((2 * l + 2 + (k + 2)).factorial : ℝ) * (3 * K) ^ (2 * l + 2 + (k + 2)) := by
  let d := 2 * l + 2 + (k + 2)
  have hm : ∀ g ∈ tail U W k, Control i j ν B v f U K g := by
    simp only [tail, Multiset.forall_mem_cons]
    exact ⟨hW, hW, fun g hg => Multiset.eq_of_mem_replicate hg ▸ hU⟩
  have hn := entry_nonneg h hij hv (fun x hx => (hf x hx).nonneg)
    (P := Multiset.replicate k U) (fun g hg => Multiset.eq_of_mem_replicate hg ▸ hU.nonneg)
    (M := tail U W k) (fun g hg => (hm g hg).nonneg) (l + 2) l
  have hb := entry_le h hij hv h1 hf hU.nonneg (k := k) (p := l + 2) (n := l) (d := d)
    (by simp only [d]; omega) hm (by simp [tail, d]; omega)
  rw [weigh_even h hij, abs_mul, abs_of_nonneg hn, abs_of_nonneg (by positivity)]
  have hc : ((2 * l + 2).choose (l + 2) : ℝ) / 2 ^ (2 * l + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow _ _
  refine (mul_le_of_le_one_left hn hc).trans (hb.trans ?_)
  have h0 : 0 ≤ K := le_trans (Duration.windowed_nonneg h hij (by simpa using hU.nonneg)
    (by simpa using hU.nonneg)) hU.one
  rw [mul_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (count_power _) (by positivity)

/-- Rescale both magnetic windows, leaving the double labels unchanged. -/
theorem weigh_smul (U W : Window) (k : ℕ) (F : SpinConfiguration N → ℝ) (r : ℝ) :
    weigh i j ν (r • U) (r • W) k F = r ^ (2 * (k + 2)) * weigh i j ν U W k F := by
  rw [weigh, weigh, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [field, Duration.window_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he (z w : ℂ) : (((r : ℂ) * z) ^ 2 * ((r : ℂ) * w) ^ 2).re =
      r ^ 4 * (z ^ 2 * w ^ 2).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast; ring
  rw [he, mul_pow |r|, sq_abs, mul_pow, pow_mul r 2, pow_add]
  ring

theorem weigh_bound (h : BoundaryState β ν) (hij : i ≠ j) (hv : ∀ x ∈ B, 0 ≤ v x)
    (h1 : ∑ x ∈ B, v x = 1) {R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ B, Control i j ν B v f (R⁻¹ • U) (K / R) (f x))
    (hU : Control i j ν B v f (R⁻¹ • U) (K / R) (R⁻¹ • U))
    (hW : Control i j ν B v f (R⁻¹ • U) (K / R) (R⁻¹ • W)) (k l : ℕ) :
    R ^ (2 * l + 2) * |weigh i j ν U W k (fun σ => mild i j B v f σ ^ (2 * l + 2))| ≤
      ((2 * l + 2 + (k + 2)).factorial : ℝ) * (3 * K) ^ (2 * l + 2 + (k + 2)) * R ^ (k + 2) := by
  have hb := weigh_standard h hij hv h1 hf hU hW k l
  rw [weigh_smul, abs_mul, abs_of_pos (by positivity), inv_pow, inv_mul_eq_div,
    div_le_iff₀ (by positivity)] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R ^ (2 * l + 2))).trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_add R (2 * l + 2), pow_mul R 2, ← pow_mul,
    mul_comm 2 (k + 2), pow_mul]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
