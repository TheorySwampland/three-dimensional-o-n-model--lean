module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import MaximalCorrelation.TwoBlock
public import MaximalCorrelation.Transfer

/-! Reflection of tables of labels, large-charge/tensorhardy.md. The real part of
a table which carries a charge is a centred local observable, and its
covariances are again tables. The estimates of the transfer between parallel
coordinate or face-diagonal mirrors are therefore estimates of tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory ProbabilityTheory
open Chain (continuous_labels table_eq)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 signedPermutation)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {P M P' M' : Multiset Site} {K J : ℤ}

/-- The real part of the product of labels. -/
def signal (i j : Fin N) (P M : Multiset Site) (σ : SpinConfiguration N) : ℝ :=
  (labels i j P M σ).re

theorem continuous_signal (i j : Fin N) (P M : Multiset Site) : Continuous (signal i j P M) :=
  Complex.continuous_re.comp (continuous_labels i j P M)

theorem signal_local (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N)
    (P M : Multiset Site) : IsLocalL2 ν.toMeasure {x | x ∈ P + M} (signal i j P M) := by
  refine ⟨(continuous_signal i j P M).measurable,
    (continuous_signal i j P M).memLp_of_hasCompactSupport (.of_compactSpace _), fun σ τ h => ?_⟩
  have hp (x : Site) (hx : x ∈ P + M) : σ x = τ x := h x hx
  simp only [signal, labels]
  have h₁ : P.map (fun x => coord i j (σ x)) = P.map fun x => coord i j (τ x) :=
    Multiset.map_congr rfl fun x hx => by rw [hp x (Multiset.mem_add.mpr (.inl hx))]
  have h₂ : M.map (fun x => starRingEnd ℂ (coord i j (σ x))) =
      M.map fun x => starRingEnd ℂ (coord i j (τ x)) :=
    Multiset.map_congr rfl fun x hx => by rw [hp x (Multiset.mem_add.mpr (.inr hx))]
  rw [h₁, h₂]

theorem finite_site (P : Multiset Site) : {x | x ∈ P}.Finite :=
  P.toFinset.finite_toSet.subset fun _ hx => Multiset.mem_toFinset.mpr hx

theorem signal_comp (i j : Fin N) (P M : Multiset Site) (f : Site → Site)
    (σ : SpinConfiguration N) : signal i j P M (σ ∘ f) = signal i j (P.map f) (M.map f) σ := by
  simp only [signal, labels, Multiset.map_map, Function.comp_def]

/-- Two signals of the same nonzero charge. -/
theorem covariance_signal (h : IsIsotropic ν) (hij : i ≠ j) (hq : P.card ≠ M.card)
    (hc : P.card + M'.card = M.card + P'.card) :
    covariance (signal i j P M) (signal i j P' M') ν.toMeasure =
      table i j ν (P + M') (M + P') / 2 := by
  have hi (A B : Multiset Site) : Integrable (signal i j A B) ν.toMeasure :=
    (continuous_signal i j A B).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ σ, signal i j P M σ ∂ν.toMeasure) = 0 :=
    (table_eq i j ν P M).symm.trans (table_neutral h hij hq)
  have hn : (∫ σ, signal i j (P + P') (M + M') σ ∂ν.toMeasure) = 0 :=
    (table_eq i j ν _ _).symm.trans
      (table_neutral h hij (by rw [Multiset.card_add, Multiset.card_add]; omega))
  have he (σ) : (signal i j P M * signal i j P' M') σ =
      (signal i j (P + M') (M + P') σ + signal i j (P + P') (M + M') σ) / 2 := by
    have h1 : labels i j (P + M') (M + P') σ =
        labels i j P M σ * starRingEnd ℂ (labels i j P' M' σ) := by
      rw [conj_labels]
      simp only [labels, Multiset.map_add, Multiset.prod_add]
      ring
    have h2 : labels i j (P + P') (M + M') σ = labels i j P M σ * labels i j P' M' σ := by
      simp only [labels, Multiset.map_add, Multiset.prod_add]
      ring
    simp only [signal, Pi.mul_apply, h1, h2, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [covariance_eq_sub (signal_local ν i j P M).memLp (signal_local ν i j P' M').memLp, hz,
    zero_mul, sub_zero]
  simp only [he]
  rw [integral_div, integral_add (hi _ _) (hi _ _), hn, add_zero, table_eq]
  rfl

theorem pair_signal (h : IsIsotropic ν) (hij : i ≠ j) (hq : P.card ≠ M.card)
    (hc : P.card + M'.card = M.card + P'.card) (n : Normal) (K : ℤ) (a : ℕ) :
    n.pair ν.toMeasure K (signal i j P M) (signal i j P' M') a =
      table i j ν (P + M'.map (n.mirror (K - a))) (M + P'.map (n.mirror (K - a))) / 2 := by
  simp only [Normal.pair, signal_comp]
  exact covariance_signal h hij hq (by simpa only [Multiset.card_map] using hc)

/-- Two parallel mirrors between the two halves of a table. Each half is
compared with its own reflection. -/
theorem table_mirror (h : BoundaryState β ν) (hij : i ≠ j) (n : Normal) (hKJ : K ≤ J)
    (hq : P.card ≠ M.card) (hc : P.card + M'.card = M.card + P'.card)
    (hu : ∀ x ∈ P + M, J ≤ n.ht x) (hl : ∀ x ∈ P' + M', n.ht x ≤ K) :
    table i j ν (P + M') (M + P') ^ 2 ≤
      table i j ν (P + M.map (n.mirror J)) (M + P.map (n.mirror J)) *
        table i j ν (P' + M'.map (n.mirror K)) (M' + P'.map (n.mirror K)) := by
  have hr := (reflected h).1
  have hs : Set.MapsTo (n.mirror K) {x | x ∈ P' + M'} {x | K ≤ n.ht x} := by
    intro x hx
    change K ≤ n.ht (n.mirror K x)
    have := hl x hx
    rw [n.ht_mirror]
    omega
  have ht := (n.mirror_positive hr K).covariance_sq_le_of_opposite (n.mirror_preserving hr K)
    (n.mirror_involutive K) (finite_site (P + M)) (fun x hx => hKJ.trans (hu x hx))
    (finite_site (P' + M')) hs (signal_local ν i j P M) (signal_local ν i j P' M')
  have hm := n.pair_antitone hr (finite_site (P + M)) (fun x hx => hu x hx)
    (signal_local ν i j P M) (Nat.zero_le (J - K).toNat)
  have hq' : P'.card ≠ M'.card := by omega
  rw [pair_signal h.isotropic hij hq (add_comm _ _), pair_signal h.isotropic hij hq (add_comm _ _),
    Nat.cast_zero, sub_zero, show J - ((J - K).toNat : ℤ) = K by omega] at hm
  simp only [signal_comp] at ht
  rw [covariance_signal h.isotropic hij hq hc,
    covariance_signal h.isotropic hij hq (by simp only [Multiset.card_map]; omega),
    covariance_signal h.isotropic hij hq' (by simp only [Multiset.card_map]; omega)] at ht
  have hp := Chain.table_nonneg hij h (P' + M'.map (n.mirror K)) (M' + P'.map (n.mirror K))
  have := mul_le_mul_of_nonneg_right hm hp
  linarith

/-- A plane between the double label and two ordinary ones. -/
theorem triple_mirror (h : BoundaryState β ν) (hij : i ≠ j) (n : Normal) {K : ℤ}
    (hK : 0 ≤ K) {u v : Site} (hu : K ≤ n.ht u) (hv : K ≤ n.ht v) :
    triple i j ν 0 u v ^ 2 ≤ table i j ν {n.mirror K u, n.mirror K v} {u, v} *
      charge i j 2 ν (n.mirror K 0) := by
  have ht := table_mirror (P := 0) (M := {u, v}) (P' := 0) (M' := {0, 0}) h hij n (le_refl K)
    (by simp) (by simp) (by simpa using ⟨hu, hv⟩) (by simpa using hK)
  simp only [Multiset.map_zero, zero_add, add_zero, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton] at ht
  simp only [← Multiset.insert_eq_cons] at ht
  rwa [table_double h.stationary, zero_sub, charge_neg h.stationary] at ht

theorem triple_symm (h : BoundaryState β ν) (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) (u v : Site) :
    triple i j ν 0 (signedPermutation π ε u) (signedPermutation π ε v) = triple i j ν 0 u v := by
  have ht := table_symm (i := i) (j := j) h π hε {0, 0} {u, v}
  have h0 : signedPermutation π ε 0 = 0 := by ext; simp [signedPermutation]
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h0, triple]
    using ht

/-- One step along a normal, for charges of any order. -/
theorem charge_step (h : BoundaryState β ν) (hij : i ≠ j) {k : ℕ} (hk : k ≠ 0) {b : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hM : ∀ y : Site, (b : ℝ) ≤ dist y 0 → charge i j k ν y ≤ A)
    (n : Normal) {x : Site} (hx : 4 * (b : ℤ) ≤ n.ht x) :
    |charge i j k ν (x + n.v) - charge i j k ν x| ≤ A / ((b : ℝ) + 1) := by
  have hr := (reflected h).1
  let F (z : Site) := signal i j (.replicate k z) 0
  let L : ℤ := 3 * b
  let y := (2 * (b : ℤ)) • n.v
  have hy : n.ht y = 4 * (b : ℤ) := by unfold y; rw [n.ht_zsmul_v]; ring
  have hfin (z : Site) : {w | w ∈ Multiset.replicate k z + 0}.Finite := finite_site _
  have hu (z : Site) (hz : 4 * (b : ℤ) ≤ n.ht z) :
      {w | w ∈ Multiset.replicate k z + 0} ⊆ {w | L ≤ n.ht w} := by
    intro w hw
    rw [Set.mem_ofPred_eq, add_zero] at hw
    rw [Multiset.eq_of_mem_replicate hw]
    change L ≤ n.ht z
    unfold L
    omega
  have hp (z w : Site) (a : ℕ) : n.pair ν.toMeasure L (F z) (F w) a =
      charge i j k ν (z - n.mirror (L - a) w) / 2 := by
    unfold F
    rw [pair_signal h.isotropic hij (by simpa using hk) (by simp), Multiset.map_replicate,
      Multiset.map_zero, add_zero, zero_add, table_replicate h.stationary, ← neg_sub,
      charge_neg h.stationary]
  have ht := n.pair_diff_le hr (hfin x) (hu x hx) (hfin y) (hu y hy.ge)
    (signal_local ν i j _ 0) (signal_local ν i j _ 0) b
  have h0 : n.mirror (L - b) y = 0 := by
    rw [Normal.mirror, hy]
    unfold y L
    rw [← add_smul, show 2 * (b : ℤ) + (3 * b - b - 4 * b) = 0 by ring, zero_smul]
  have h1 : n.mirror (L - ↑(b + 1)) y = -n.v := by
    rw [Normal.mirror, hy]
    unfold y L
    rw [← add_smul, show 2 * (b : ℤ) + (3 * b - ↑(b + 1) - 4 * b) = -1 by omega, neg_one_smul]
  have hb (w : Site) (hw : 4 * (b : ℤ) ≤ n.ht w) : charge i j k ν (w - n.mirror L w) ≤ A := by
    apply hM
    rw [dist_sub_eq_dist_add_left, zero_add, n.dist_mirror, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    exact_mod_cast (show (b : ℤ) ≤ n.ht w - L by unfold L; omega)
  change |n.pair ν.toMeasure L (F x) (F y) b - n.pair ν.toMeasure L (F x) (F y) (b + 1)| ≤
    √(n.pair ν.toMeasure L (F x) (F x) 0 * n.pair ν.toMeasure L (F y) (F y) 0) / _ at ht
  simp only [hp, Nat.cast_zero, sub_zero, h0, h1, sub_neg_eq_add] at ht
  have hg := charge_nonneg h hij k
  have hs : √(charge i j k ν (x - n.mirror L x) / 2 * (charge i j k ν (y - n.mirror L y) / 2)) ≤
      A / 2 := by
    refine (Real.sqrt_le_sqrt (mul_le_mul (div_le_div_of_nonneg_right (hb x hx) zero_le_two)
      (div_le_div_of_nonneg_right (hb y hy.ge) zero_le_two) (by linarith [hg (y - n.mirror L y)])
      (by positivity))).trans_eq (Real.sqrt_mul_self (by positivity))
  have hf := ht.trans (div_le_div_of_nonneg_right hs (by positivity))
  rw [abs_sub_comm, ← sub_div, abs_div, abs_two, div_right_comm] at hf
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
