module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Endpoint

/-! Sum over placements of four pairs in `xy-cft/flux/fourth.md`.
The two signs of a colour use distinct clusters, while different colours
may use the same sites. No injectivity of a placement is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour

open scoped ComplexConjugate

abbrev Leg := Fin 2 × Bool

abbrev Placement (t : ℝ) (n : ℕ) := Leg → ↥(sites t n)

/-- A site label for each open cluster of each colour. Only equality of
labels within a given colour is tested. -/
abbrev Cluster := Fin 2 → Site → Site

variable {t b : ℝ} {n : ℕ}

/-- One complex word, using the critical unit of its own endpoint. -/
def word (p : Placement t n) (σ : SpinConfiguration 2) : ℂ :=
  ∏ k, phase (σ (p k)) / (unit t n : ℂ)

theorem magnetic_pow (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) :
    magnetic t n σ ^ 4 = ∑ p : Placement t n, word p σ := by
  have h := Fintype.prod_sum (fun (_ : Leg) (x : ↥(sites t n)) =>
    phase (σ x) / (unit t n : ℂ))
  have he : (∑ x : ↥(sites t n), phase (σ x) / (unit t n : ℂ)) = magnetic t n σ := by
    rw [← Finset.sum_div, magnetic]
    exact congrArg (· / (unit t n : ℂ)) (Finset.sum_coe_sort _ (fun x => phase (σ x)))
  simpa only [he, Finset.prod_const, Finset.card_univ, Leg, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, word] using h

/-- The real-colour amplitude of one leg in its window unit. -/
def leg (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) (k : Leg) (x : Site) : ℝ :=
  |(σ x).val k.1| / unit t n

def amplitude (p : Placement t n) (σ : SpinConfiguration 2) : ℝ :=
  ∏ k, leg t n σ k (p k)

/-- The prescribed real pairs connect and the same-colour pairs
are on different clusters. -/
def Linked (c : Cluster) (p : Placement t n) (q : Placement 1 n) : Prop :=
  (∀ k, c k.1 (p k) = c k.1 (q k)) ∧
  ∀ j, c j (p (j, false)) ≠ c j (p (j, true))

open Classical in
def contribution (c : Cluster) (p : Placement t n) (q : Placement 1 n)
    (σ : SpinConfiguration 2) : ℝ :=
  if Linked c p q then amplitude p σ * amplitude q σ else 0

theorem contribution_nonneg (ht : 0 < t) (hn : 0 < n) (c : Cluster)
    (p : Placement t n) (q : Placement 1 n) (σ : SpinConfiguration 2) :
    0 ≤ contribution c p q σ := by
  classical
  have h {s : ℝ} (hs : 0 < s) (r : Placement s n) : 0 ≤ amplitude r σ :=
    Finset.prod_nonneg fun _ _ => div_nonneg (abs_nonneg _) (unit_pos hs hn).le
  exact ite_nonneg (mul_nonneg (h ht p) (h zero_lt_one q)) le_rfl

/-- A designated cluster's local magnetization in the units of its
own window. The selected label is the same at both ends. -/
def mass (c : Cluster) (L : Leg → Site) (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2)
    (k : Leg) : ℝ :=
  ∑ x : ↥(sites t n), if c k.1 x = L k then leg t n σ k x else 0

def Carries (c : Cluster) (t : ℝ) (n : ℕ) (b : ℝ) (σ : SpinConfiguration 2) : Prop :=
  ∃ L : Leg → Site, (∀ j, L (j, false) ≠ L (j, true)) ∧
    (∀ k, b ≤ mass c L t n σ k) ∧ (∀ k, b ≤ mass c L 1 n σ k)

private def selected (c : Cluster) (L : Leg → Site) (p : Placement t n)
    (σ : SpinConfiguration 2) : ℝ :=
  ∏ k, if c k.1 (p k) = L k then leg t n σ k (p k) else 0

private theorem selected_le {c : Cluster} {L : Leg → Site} {σ : SpinConfiguration 2}
    (ht : 0 < t) (hn : 0 < n) (hL : ∀ j, L (j, false) ≠ L (j, true))
    (p : Placement t n) (q : Placement 1 n) :
    selected c L p σ * selected c L q σ ≤ contribution c p q σ := by
  have zero {s : ℝ} {r : Placement s n} (h : ¬ ∀ k, c k.1 (r k) = L k) :
      selected c L r σ = 0 := by
    obtain ⟨k, hk⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  by_cases hp : ∀ k, c k.1 (p k) = L k
  · by_cases hq : ∀ k, c k.1 (q k) = L k
    · have hc : Linked c p q :=
        ⟨fun k => (hp k).trans (hq k).symm, fun j h =>
          hL j (((hp (j, false)).symm.trans h).trans (hp (j, true)))⟩
      simp only [contribution, ite_eq_left hc, selected, hp, hq, ite_true, amplitude, le_refl]
    · rw [zero hq, mul_zero]
      exact contribution_nonneg ht hn c p q σ
  · rw [zero hp, zero_mul]
    exact contribution_nonneg ht hn c p q σ

private theorem mass_lower {c : Cluster} {L : Leg → Site} {σ : SpinConfiguration 2}
    (hb : 0 ≤ b) (h : ∀ k, b ≤ mass c L t n σ k) :
    b ^ 4 ≤ ∑ p : Placement t n, selected c L p σ := by
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ : Leg => fun _ => hb)
    (fun k _ => h k)
  unfold mass at hprod
  rw [Fintype.prod_sum] at hprod
  simpa only [Finset.prod_const, Finset.card_univ, Leg, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, selected] using hprod

/-- On every successful sample, two endpoints on each of four clusters
give eight powers of the common mass threshold. -/
theorem Carries.lower {c : Cluster} {σ : SpinConfiguration 2}
    (h : Carries c t n b σ) (ht : 0 < t) (hn : 0 < n) (hb : 0 ≤ b) :
    b ^ 8 ≤ ∑ p : Placement t n, ∑ q : Placement 1 n, contribution c p q σ := by
  obtain ⟨L, hL, hi, ho⟩ := h
  have hi' := mass_lower hb hi
  have ho' := mass_lower hb ho
  have hprod := mul_le_mul hi' ho' (pow_nonneg hb _) ((pow_nonneg hb _).trans hi')
  rw [← pow_add, Finset.sum_mul_sum] at hprod
  exact hprod.trans (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun q _ => selected_le ht hn hL p q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Colour
