module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Rest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Slot

/-! The right side of summable/duration.md (3) as a sum over the positions of the
double labels, and the extraction of `k` negative labels together with the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {k l : ℕ}

/-- The windows of the positive legs in `S`. -/
def plus (S : Finset (Leg l)) (p : Atom l → Site) : Multiset Window :=
  S.val.map fun s => unit (p (.inl s.1))

/-- The windows of the negative legs in `T`. -/
def minus (T : Finset (Leg l)) (p : Atom l → Site) : Multiset Window :=
  T.val.map fun t => unit (p (.inr t.1))

theorem spread_add (P Q M L : Multiset Window) (σ : SpinConfiguration N) :
    spread i j (P + Q) (M + L) σ = spread i j P M σ * spread i j Q L σ := by
  simp only [spread, Multiset.map_add, Multiset.prod_add]
  ring

theorem degree_univ (a : Atom l) : degree (Finset.univ : Finset (Leg l)) Finset.univ a = 2 := by
  have hb (a : Fin l) : ((Finset.univ : Finset (Leg l)).filter fun s => s.1 = a).card = 2 := by
    rw [show ((Finset.univ : Finset (Leg l)).filter fun s => s.1 = a) =
      ({a} : Finset (Fin l)) ×ˢ (Finset.univ : Finset (Fin 2)) by ext ⟨x, y⟩; simp [eq_comm]]
    simp
  rcases a with a | a <;> exact hb a

/-- The moment of the double charge under the outer labels. -/
def moment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k l : ℕ)
    (I : Finset Site) : ℝ :=
  (∫ σ, spread i j (Multiset.replicate k (unit 0)) (Multiset.replicate k W) σ *
    ((‖∑ x ∈ I, coord i j (σ x) ^ 2‖ ^ (2 * l) : ℝ) : ℂ) ∂ν.toMeasure).re

theorem moment_eq (I : Finset Site) :
    moment i j ν W k l I = ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I),
      windowed i j ν (Multiset.replicate k (unit 0) + plus Finset.univ p)
        (Multiset.replicate k W + minus Finset.univ p) := by
  have he (σ : SpinConfiguration N) :
      ((‖∑ x ∈ I, coord i j (σ x) ^ 2‖ ^ (2 * l) : ℝ) : ℂ) =
        ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I),
          spread i j (plus Finset.univ p) (minus Finset.univ p) σ := by
    simp only [plus, minus, spread_rest]
    refine Eq.trans ?_ (Finset.prod_univ_sum (fun _ : Atom l => I)
      (fun a x => factor i j Finset.univ Finset.univ a (σ x)))
    rw [Fintype.prod_sum_type]
    simp only [factor, degree_univ, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm l 2]
  simp only [moment, he, Finset.mul_sum, ← spread_add]
  rw [integral_finsetSum _ fun p _ => integrable_spread _ _, Complex.re_sum]
  rfl

/-- The outer windows and the inner negative legs together. -/
def legs (W : Window) (k : ℕ) (p : Atom l → Site) : Fin k ⊕ Leg l → Window :=
  Sum.elim (fun _ => W) fun t => unit (p (.inr t.1))

theorem legs_map (W : Window) (p : Atom l → Site) (J : Finset (Fin k ⊕ Leg l)) :
    J.val.map (legs W k p) = Multiset.replicate J.toLeft.card W + minus J.toRight p := by
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := J)]
  simp [Finset.val_disjSum, Multiset.disjSum, legs, minus, Multiset.map_const']

theorem group_le (hg : GroupExtraction i j ν) (hW : 0 ≤ W) (p : Atom l → Site) :
    windowed i j ν (Multiset.replicate k (unit 0) + plus Finset.univ p)
        (Multiset.replicate k W + minus Finset.univ p) ≤
      2 ^ (k + 2 * l) * ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin k ⊕ Leg l)),
        windowed i j ν (Multiset.replicate k (unit 0))
            (minus J.toRight p + Multiset.replicate (k - J.toRight.card) W) *
          windowed i j ν (plus Finset.univ p)
            (Multiset.replicate J.toRight.card W + minus J.toRightᶜ p) := by
  have hu (x : Site) : (0 : Window) ≤ unit x := Finsupp.single_nonneg.mpr zero_le_one
  have hc : Fintype.card (Fin k ⊕ Leg l) = k + 2 * l := by simp [mul_comm]
  have h := hg (Fin k ⊕ Leg l) (legs W k p) (Multiset.replicate k (unit 0)) (plus Finset.univ p)
    (by rintro (a | t); exacts [hW, hu _])
    (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ hu 0)
    (fun v hv => by obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact hu _)
    (by simp [plus])
  rw [hc, Multiset.card_replicate, legs_map] at h
  have hl : (Finset.univ : Finset (Fin k ⊕ Leg l)).toLeft = Finset.univ := by ext; simp
  have hr : (Finset.univ : Finset (Fin k ⊕ Leg l)).toRight = Finset.univ := by ext; simp
  rw [hl, hr, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun J hJ => ?_))
  have hJc : J.toLeft.card + J.toRight.card = k := by
    rw [Finset.card_toLeft_add_card_toRight, (Finset.mem_powersetCard.mp hJ).2]
  have h1 : J.toLeft.card = k - J.toRight.card := by omega
  have h2 : Jᶜ.toLeft.card = J.toRight.card := by
    have : Jᶜ.toLeft = J.toLeftᶜ := by ext; simp
    rw [this, Finset.card_compl, Fintype.card_fin]
    omega
  have h3 : Jᶜ.toRight = J.toRightᶜ := by ext; simp
  rw [legs_map, legs_map, h1, h2, h3, add_comm (Multiset.replicate _ W)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
