module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Source
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Bound

/-! The Taylor coefficients of the quotient of a source polynomial and of one insertion,
plateau/score.md (4). With nonnegative residues they are moments of the reciprocal
roots, and every closed relation between them passes to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Polynomial Filter Set
open scoped Topology
open StatisticalMechanics.LeeYang
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang (powerSum powerSum_eq powerSum_of_splits)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole (Resolves blade mul_blade along)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (StableAt jet jet_eq jet_cont
  sectionCoeff tendsto_section applyList adjust continuous_perturb StableAt.resolves)
open MvPolynomial (affineLineRestriction)

theorem jet_unique {a b s : ℕ → ℝ} (h0 : a 0 = 1)
    (h : ∀ n, b n = ∑ i ∈ Finset.range (n + 1), s i * a (n - i)) (n : ℕ) : jet a b n = s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hs : ∑ i ∈ Finset.range n, jet a b i * a (n - i) =
        ∑ i ∈ Finset.range n, s i * a (n - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    rw [jet_eq, h, hs, Finset.sum_range_succ, Nat.sub_self, h0, mul_one]
    ring

variable {p q : ℝ[X]} {a : ℝ}

theorem blade_coeff (ha : p.IsRoot a) (h0 : a ≠ 0) (n : ℕ) :
    (blade p a).coeff n = -∑ i ∈ Finset.range (n + 1), a⁻¹ ^ (i + 1) * p.coeff (n - i) := by
  have hm := mul_blade ha
  induction n with
  | zero =>
    have h := congrArg (fun r : ℝ[X] => r.coeff 0) hm
    simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub] at h
    rw [Finset.sum_range_one, zero_add, pow_one, Nat.sub_zero, ← h]
    field_simp
  | succ n ih =>
    have h := congrArg (fun r : ℝ[X] => r.coeff (n + 1)) hm
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h
    rw [Finset.sum_range_succ']
    simp only [Nat.reduceSubDiff, zero_add, pow_one, Nat.sub_zero]
    have h1 : ∑ i ∈ Finset.range (n + 1), a⁻¹ ^ (i + 1 + 1) * p.coeff (n - i) =
        -(a⁻¹ * (blade p a).coeff n) := by
      rw [ih, mul_neg, neg_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← h]
    field_simp
    ring

/-- The coefficients of the quotient are moments of the reciprocal roots. -/
theorem jet_moment (h0 : p.eval 0 = 1) (h : Resolves p q) : ∃ d : ℝ → ℝ,
    (∀ a ∈ p.roots.toFinset, 0 ≤ d a) ∧ ∀ n, jet p.coeff q.coeff n =
      -∑ a ∈ p.roots.toFinset, d a * a⁻¹ ^ (n + 1) := by
  obtain ⟨d, hd, hq⟩ := h
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hr {a : ℝ} (ha : a ∈ p.roots.toFinset) : p.IsRoot a :=
    (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
  have hne {a : ℝ} (ha : a ∈ p.roots.toFinset) : a ≠ 0 := by
    rintro rfl
    have := hr ha
    rw [IsRoot.def, h0] at this
    exact one_ne_zero this
  refine ⟨d, hd, jet_unique (by rw [coeff_zero_eq_eval_zero, h0]) fun n => ?_⟩
  rw [hq, finsetSum_coeff]
  simp only [coeff_C_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [blade_coeff (hr ha) (hne ha), mul_neg, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- The square of a reciprocal root is at most the sum of the squares of all. -/
theorem root_square_le (hs : p.Splits) (h0 : p.eval 0 = 1) (ha : a ∈ p.roots.toFinset) :
    a⁻¹ ^ 2 ≤ p.coeff 1 ^ 2 - 2 * p.coeff 2 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hr : p.IsRoot a := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
  have hne : a ≠ 0 := by
    rintro rfl
    rw [IsRoot.def, h0] at hr
    exact one_ne_zero hr
  have hm := mul_blade hr
  obtain ⟨b, hb⟩ : ∃ b, b = C (-a) * blade p a := ⟨_, rfl⟩
  have hpb : p = (1 - C a⁻¹ * X) * b := by
    rw [hb]
    nth_rw 1 [← hm]
    have : (1 - C a⁻¹ * X) * C (-a) = X - C a := by
      rw [sub_mul, one_mul, mul_right_comm, ← C_mul, show a⁻¹ * -a = -1 by field_simp]
      simp
      ring
    rw [← mul_assoc, this]
  have hbs : b.Splits := by
    rw [hb]
    refine Splits.C_mul (Splits.of_dvd hs hp ⟨X - C a, ?_⟩) _
    rw [mul_comm, hm]
  have hb0 : b.eval 0 = 1 := by
    have := congrArg (eval 0) hpb
    simpa [h0] using this.symm
  obtain ⟨k, r, hk⟩ := powerSum_of_splits hbs hb0
  have hb0' : b.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hb0]
  have h1 : 0 ≤ b.coeff 1 ^ 2 - 2 * b.coeff 2 := by
    have h2 : powerSum b.coeff 1 = b.coeff 1 ^ 2 - 2 * b.coeff 2 := by
      rw [powerSum_eq, Finset.sum_range_one, powerSum_eq]
      simp [hb0']
      ring
    rw [← h2, hk]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : p.coeff 1 = b.coeff 1 - a⁻¹ := by
    rw [hpb, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, show (1:ℕ) = 0 + 1 from rfl,
      coeff_X_mul, hb0', mul_one]
  have e2 : p.coeff 2 = b.coeff 2 - a⁻¹ * b.coeff 1 := by
    rw [hpb, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, show (2:ℕ) = 1 + 1 from rfl,
      coeff_X_mul]
  rw [e1, e2]
  linarith [sq_nonneg (b.coeff 1), show (b.coeff 1 - a⁻¹) ^ 2 - 2 * (b.coeff 2 - a⁻¹ * b.coeff 1) =
    b.coeff 1 ^ 2 - 2 * b.coeff 2 + a⁻¹ ^ 2 by ring]

/-- The three relations between the moments which enter the fourth charge. -/
def Moments (a b : ℕ → ℝ) : Prop :=
  0 ≤ -jet a b 5 ∧ 0 ≤ -jet a b 9 ∧ -jet a b 7 ≤ (a 1 ^ 2 - 2 * a 2) ^ 2 * -jet a b 3

theorem Moments.of_resolves (hs : p.Splits) (h0 : p.eval 0 = 1) (h : Resolves p q) :
    Moments p.coeff q.coeff := by
  obtain ⟨d, hd, hj⟩ := jet_moment h0 h
  simp only [Moments, hj, neg_neg]
  refine ⟨Finset.sum_nonneg fun a ha => mul_nonneg (hd a ha) (Even.pow_nonneg (by decide) _),
    Finset.sum_nonneg fun a ha => mul_nonneg (hd a ha) (Even.pow_nonneg (by decide) _), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (root_square_le hs h0 ha) 2
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
    (show 0 ≤ a⁻¹ ^ 4 from Even.pow_nonneg (by decide) _)) (hd a ha)
  calc _ = d a * ((a⁻¹ ^ 2) ^ 2 * a⁻¹ ^ 4) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

theorem isClosed_moments : IsClosed {x : (ℕ → ℝ) × (ℕ → ℝ) | Moments x.1 x.2} := by
  have h (n : ℕ) : Continuous fun x : (ℕ → ℝ) × (ℕ → ℝ) => -jet x.1 x.2 n := (jet_cont n).neg
  have h1 (n : ℕ) : Continuous fun x : (ℕ → ℝ) × (ℕ → ℝ) => x.1 n :=
    (continuous_apply n).comp continuous_fst
  exact (isClosed_le continuous_const (h 5)).inter ((isClosed_le continuous_const (h 9)).inter
    (isClosed_le (h 7) ((((h1 1).pow 2).sub ((h1 2).const_mul 2)).pow 2 |>.mul (h 3))))

variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {e w : Axis J N → ℝ}

/-- One insertion in a causal direction on the line of another causal direction. -/
theorem moments_of_admits [Nonempty J] {H : (J → Spin N) → ℝ} (h : Admits i H)
    (he : e ∈ causal J i) (hw : w ∈ causal J i) :
    Moments (sectionCoeff H i e []) (sectionCoeff H i e [w]) := by
  obtain ⟨hc, x, P, M, r, _, hs, hr⟩ := h
  let K (σ) := H σ + r
  have ha (j) : sectionCoeff H i e j = sectionCoeff K i e j := by
    funext n
    rw [sectionCoeff, sectionCoeff, show K = (fun σ => H σ + r) from rfl, mean_add_const]
  rw [ha [], ha [w]]
  have hn : ∀ᶠ m in atTop, MvPolynomial.eval x (P m) ≠ 0 := by
    have ht : Tendsto (fun m => (MvPolynomial.eval x (P m) : ℂ)) atTop (𝓝 (partition K : ℂ)) := by
      simpa only [integral_complex_ofReal, partition, K] using hr.tendsto
    exact (ht.eventually_ne (Complex.ofReal_ne_zero.mpr (StatisticalMechanics.LeeYang.partition_pos (hc.add_const r)).ne')).mono
      (fun _ h => Complex.ofReal_ne_zero.mp h)
  refine isClosed_moments.mem_of_tendsto
    ((tendsto_section (hc.add_const r) hr he.1 (by simp)).prodMk_nhds
      (tendsto_section (hc.add_const r) hr he.1 (l := [w]) (by simp [hw.1]))) ?_
  filter_upwards [eventually_gt_atTop 0, hn, (tendsto_level J).eventually (eventually_gt_atTop 0)]
    with m hm hx hd
  have hP : StableAt i (level J m) (P m) := hs m hm
  -- a positive field moves both directions into the open cone
  let c := beam (fun _ : J => 1) i
  have hcf : c ∈ future J i := future_beam i (fun _ => one_pos)
  have hb (j : List (Axis J N → ℝ)) :
      Tendsto (fun s => along x (adjust c s e) (MvPolynomial.eval x (P m))⁻¹
        (applyList (j.map (adjust c s)) (P m))) (𝓝[>] (0:ℝ))
          (𝓝 (along x e (MvPolynomial.eval x (P m))⁻¹ (applyList j (P m)))) := by
    have ht := ((continuous_perturb hP.1 j x e c (MvPolynomial.eval x (P m))⁻¹).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [show adjust c 0 = id from funext fun v => by simp [adjust], List.map_id, id_eq]
      using ht
  refine isClosed_moments.mem_of_tendsto ((hb []).prodMk_nhds (hb [w])) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsc := future_smul hcf (show 0 < s from hs)
  have h1 := hP.resolves hd (causal_add_future he hsc) (causal_add_future hw hsc) x
  exact Moments.of_resolves (((hP.2 _ (causal_add_future he hsc)).2 x).C_mul _)
    (by
      change eval 0 (C _ * affineLineRestriction x (adjust c s e) (P m)) = 1
      rw [eval_mul, eval_C, line_zero, inv_mul_cancel₀ hx]) (h1.scale (inv_ne_zero hx))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
