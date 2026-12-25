module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Degree
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Extract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Head

/-! The moment of the double charge under the outer labels at one scale,
summable/duration.md, from (4) and (5). The rates enter only once and the arm mass
is not divided out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {k l : ℕ} {r C Ξ : ℝ} {I V Q : Finset Site} {X : ℕ → ℝ}

/-- The constant of (4), including the lower arm mass. -/
def headCost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k : ℕ)
    (C : ℝ) : ℝ :=
  k.factorial * arm i j ν W k *
    (k * (k * k * C + 1) ^ (k - 1) * (arm i j ν W (k - 1))⁻¹ ^ (k - 1))

/-- One choice of the labels which stay with the origin, for given positions. -/
theorem choice_le (hpos : Positive i j ν) (hx : RootExchange i j ν) (hi : RootInterlacing i j ν)
    (hb : RowBound i j ν) (hW : 0 ≤ W) (h1 : two i j ν (unit 0) W = 1) (hk : 2 ≤ k)
    (hr : 0 < r) (hC : 0 ≤ C) (hY : ∀ y ∈ I, r * two i j ν (unit 0) (unit y) ≤ C)
    (hO : ∀ x ∈ I, two i j ν (unit x) W ≤ C) (hA : 0 < arm i j ν W k)
    (hB : 0 < arm i j ν W (k - 1)) {p : Atom l → Site} (hp : ∀ a, p a ∈ I) (R : Finset (Leg l))
    (hR : R.card ≤ k) :
    windowed i j ν (Multiset.replicate k (unit 0))
          (minus R p + Multiset.replicate (k - R.card) W) *
        windowed i j ν (plus Finset.univ p) (Multiset.replicate R.card W + minus Rᶜ p) ≤
      headCost i j ν W k C * ((2 * l : ℝ) ^ 2 * C + 1) ^ k *
        ∑ T ∈ Finset.powersetCard (Rᶜ : Finset (Leg l)).card Finset.univ,
          (r⁻¹ ^ R.card * ((1 + ∑ t ∈ R, r * visit i j ν W k (p (.inr t.1))) *
            rest i j ν T Rᶜ p)) := by
  have hu (x : Site) : (0 : Window) ≤ unit x := unit_nonneg x
  have hm (S : Finset (Leg l)) : ∀ v ∈ minus S p, 0 ≤ v := fun v hv => by
    obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact hu _
  have hps (S : Finset (Leg l)) : ∀ v ∈ plus S p, 0 ≤ v := fun v hv => by
    obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact hu _
  have hrest (S T : Finset (Leg l)) : 0 ≤ rest i j ν S T p := hpos _ _ (hps S) (hm T)
  let Y : Multiset Site := R.val.map fun t => p (.inr t.1)
  have hYc : Y.card = R.card := by simp [Y]
  have hYm : Y.map unit = minus R p := by simp [Y, minus, Multiset.map_map]
  have hvis (y : Site) : 0 ≤ visit i j ν W k y := by
    refine div_nonneg (hpos _ _ (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ hu 0) fun v hv => ?_)
      (mul_nonneg (Nat.cast_nonneg _) hA.le)
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hu y
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hhead := head_le hpos hi hb hW h1 hk hr.le hC (Y := Y) (fun y hy => by
    obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hy; exact hY _ (hp _)) (hYc ▸ hR) hA hB
  rw [hYc, hYm] at hhead
  have hYs : (Y.map fun y => r * visit i j ν W k y).sum =
      ∑ t ∈ R, r * visit i j ν W k (p (.inr t.1)) := by
    simp only [Y, Multiset.map_map, Function.comp_def]
    rfl
  rw [hYs] at hhead
  set v := ∑ t ∈ R, r * visit i j ν W k (p (.inr t.1))
  have hv : 0 ≤ v := Finset.sum_nonneg fun t _ => mul_nonneg hr.le (hvis _)
  have hH : 0 ≤ headCost i j ν W k C := by unfold headCost; positivity
  have hcard : (Finset.univ : Finset (Leg l)).card = (minus Rᶜ p).card + R.card := by
    rw [minus, Multiset.card_map, Finset.card_val, Finset.card_compl, Finset.card_univ]
    have := Finset.card_le_univ R
    omega
  obtain ⟨T, _, hTc, htail⟩ := extract hpos hx (f := fun s : Leg l => unit (p (.inl s.1)))
    (fun _ => hu _) hW hC R.card Finset.univ (fun s _ => hO _ (hp _)) (minus Rᶜ p) (hm _) hcard
  have hTc' : T.card = (Rᶜ : Finset (Leg l)).card := by rw [hTc]; simp [minus]
  have hE : ((Finset.univ : Finset (Leg l)).card : ℝ) ^ 2 * C ≤ (2 * l : ℝ) ^ 2 * C + 1 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hE1 : 1 ≤ (2 * l : ℝ) ^ 2 * C + 1 := le_add_of_nonneg_left (by positivity)
  have htail' : windowed i j ν (plus Finset.univ p) (Multiset.replicate R.card W + minus Rᶜ p) ≤
      ((2 * l : ℝ) ^ 2 * C + 1) ^ k * rest i j ν T Rᶜ p :=
    htail.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hE _).trans
      (pow_le_pow_right₀ hE1 hR)) (hrest T Rᶜ))
  have hhead' : windowed i j ν (Multiset.replicate k (unit 0))
      (minus R p + Multiset.replicate (k - R.card) W) ≤
      r⁻¹ ^ R.card * (headCost i j ν W k C * (1 + v)) := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀' (pow_pos hr _)]
    exact hhead.trans_eq (by unfold headCost; ring)
  have hterm : ∀ S ∈ Finset.powersetCard (Rᶜ : Finset (Leg l)).card Finset.univ,
      0 ≤ r⁻¹ ^ R.card * ((1 + v) * rest i j ν S Rᶜ p) := fun S _ =>
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (hrest S _))
  calc
    _ ≤ (r⁻¹ ^ R.card * (headCost i j ν W k C * (1 + v))) *
        (((2 * l : ℝ) ^ 2 * C + 1) ^ k * rest i j ν T Rᶜ p) := by
      refine mul_le_mul hhead' htail' (hpos _ _ (hps _) fun w hw => ?_) (by positivity)
      rcases Multiset.mem_add.mp hw with hw | hw
      · exact (Multiset.eq_of_mem_replicate hw) ▸ hW
      · exact hm _ w hw
    _ = headCost i j ν W k C * ((2 * l : ℝ) ^ 2 * C + 1) ^ k *
        (r⁻¹ ^ R.card * ((1 + v) * rest i j ν T Rᶜ p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum hterm
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc'⟩)) (by positivity)

/-- Sum over the positions for fixed labels. -/
theorem position_sum_le (hpos : Positive i j ν) (ht : IsTranslationInvariant ν) (hl : 1 ≤ l)
    (hr : 0 < r) (hW : 0 ≤ W) (hA : 0 < arm i j ν W k) (hQ : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q)
    (hX : ∀ e ≤ 2, 0 < X e)
    (h : ∀ e ≤ 2, ∫ σ, ‖∑ x ∈ Q, coord i j (σ x) ^ e‖ ^ (2 * l) ∂ν.toMeasure ≤ X e ^ (2 * l))
    (hΞ : ∀ (S T : Finset (Leg l)) (n : ℕ), n ≤ k → S.card + n = 2 * l → T.card + n = 2 * l →
      r⁻¹ ^ n * ∏ a, X (degree S T a) ≤ Ξ)
    (R T : Finset (Leg l)) (hR : R.card ≤ k) (hT : T.card = Rᶜ.card) :
    (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I),
        (r⁻¹ ^ R.card * ((1 + ∑ t ∈ R, r * visit i j ν W k (p (.inr t.1))) *
          rest i j ν T Rᶜ p)) ≤
      (I.card + k * ∑ y ∈ I, r * visit i j ν W k y) * Ξ := by
  have hvis (y : Site) : 0 ≤ r * visit i j ν W k y := by
    refine mul_nonneg hr.le (div_nonneg (hpos _ _
      (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0) fun v hv => ?_)
      (mul_nonneg (Nat.cast_nonneg _) hA.le))
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hav (c : Atom l) (φ : Site → ℝ) (hφ : ∀ x ∈ I, 0 ≤ φ x) :=
    rest_average hpos ht T Rᶜ hQ c hφ (fun a => hX _ (degree_le T Rᶜ a))
      (fun a => h _ (degree_le T Rᶜ a))
  have hone := hav (.inl ⟨0, hl⟩) (fun _ => 1) fun _ _ => zero_le_one
  have hRc : (Rᶜ : Finset (Leg l)).card + R.card = 2 * l := by
    rw [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ R)]
    simp [mul_comm]
  have hz := hΞ T Rᶜ R.card hR (hT ▸ hRc) hRc
  set P := ∏ a, X (degree T Rᶜ a)
  set v := ∑ y ∈ I, r * visit i j ν W k y
  have hv : 0 ≤ v := Finset.sum_nonneg fun y _ => hvis y
  have hsum : (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I),
      ((1 + ∑ t ∈ R, r * visit i j ν W k (p (.inr t.1))) * rest i j ν T Rᶜ p) ≤
      (I.card + k * v) * P := by
    have hP : 0 ≤ P := Finset.prod_nonneg fun a _ => (hX _ (degree_le T Rᶜ a)).le
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm, mul_add, Finset.mul_sum (s := R)]
    refine add_le_add (by simpa using hone) ?_
    refine (Finset.sum_le_card_nsmul R _ (v * P) fun t _ =>
      hav (.inr t.1) (fun y => r * visit i j ν W k y) fun y _ => hvis y).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (mul_nonneg hv hP)
  rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ ≤ r⁻¹ ^ R.card * ((I.card + k * v) * P) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (I.card + k * v) * (r⁻¹ ^ R.card * P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
