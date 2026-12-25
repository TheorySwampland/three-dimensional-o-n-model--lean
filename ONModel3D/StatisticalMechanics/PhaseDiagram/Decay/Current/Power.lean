module

public import MaximalCorrelation.Transfer
public import MaximalCorrelation.Shift
public import NonzeroQFT.HankelSpectrum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Extrapolate
import Mathlib.Algebra.Order.Ring.Pow

/-! High differences of a pairing across a gap, for the coordinate and the
face-diagonal normals, ward/flux/chart.md. The spectral measure of one normal
transfer replaces its complex powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory ProbabilityTheory fwdDiff Finset
open QFTInfra.LatticeMaximalCorrelation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  (n : Normal) {A B : Set Site} {F G : Configuration S → ℝ} {I : Type*}

theorem pair_shift_right (μ : Measure (Configuration S)) (k : ℤ) (F G : Configuration S → ℝ)
    (j d : ℕ) : n.pair μ k F (shift (d • n.v) G) j = n.pair μ k F G (j+d) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [succ_nsmul', ← shift_shift]
    exact (n.pair_translate_right μ k F (shift (d • n.v) G) j).trans
      ((ih (j+1)).trans (by congr 1; omega))

/-- A finite combination of forward shifts. -/
def comb (J : Finset I) (c : I → ℝ) (d : I → ℕ) (F : Configuration S → ℝ) : Configuration S → ℝ :=
  fun ω => ∑ i ∈ J, c i * shift (d i • n.v) F ω

theorem comb_local (hμ : IsReflectionPositiveState μ) (hA : A.Finite) {k : ℤ}
    (hs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) (J : Finset I) (c : I → ℝ) (d : I → ℕ) :
    ∃ A' : Set Site, A'.Finite ∧ A' ⊆ {x | k ≤ n.ht x} ∧ IsLocalL2 μ A' (comb n J c d F) := by
  refine ⟨⋃ i ∈ J, (d i • n.v + ·) '' A,
    J.finite_toSet.biUnion fun i _ => hA.image _,?_,?_⟩
  · refine Set.iUnion₂_subset fun i _ => ?_
    rintro _ ⟨x,hx,rfl⟩
    have := hs hx
    simp only [Set.mem_ofPred_eq, map_add, n.ht_nsmul_v] at this ⊢
    omega
  · exact IsLocalL2.fun_sum fun i hi => ((hF.shift_image hμ _).mono
      (Set.subset_biUnion_of_mem (u := fun i => (d i • n.v + ·) '' A) hi)).const_mul _

theorem pair_comb_right (hμ : IsReflectionPositiveState μ) (k : ℤ) (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) [IsFiniteMeasure μ] (J : Finset I) (c : I → ℝ) (d : I → ℕ) (j : ℕ) :
    n.pair μ k F (comb n J c d G) j = ∑ i ∈ J, c i * n.pair μ k F G (j + d i) := by
  have hm (i : I) : MemLp (fun ω => c i * shift (d i • n.v) G (ω ∘ n.mirror (k-j))) 2 μ :=
    ((mem_shift hμ _ hG).comp_measurePreserving (n.mirror_preserving hμ (k-j))).const_mul _
  unfold Normal.pair comb
  rw [covariance_fun_sum_right' (fun i _ => hm i) hF]
  refine sum_congr rfl fun i _ => ?_
  rw [covariance_const_mul_right]
  congr 1
  exact pair_shift_right n μ k F G j (d i)

theorem pair_comb (hμ : IsReflectionPositiveState μ) (k : ℤ) (hG : MemLp G 2 μ)
    [IsFiniteMeasure μ] (J : Finset I) (c : I → ℝ) (d : I → ℕ) (j : ℕ)
    (hW : MemLp (comb n J c d G) 2 μ) :
    n.pair μ k (comb n J c d G) (comb n J c d G) j =
      ∑ i ∈ J, ∑ l ∈ J, c i * c l * n.pair μ k G G (j + d i + d l) := by
  rw [pair_comb_right n hμ k hW hG]
  refine sum_congr rfl fun i _ => ?_
  rw [n.pair_comm hμ k hW hG, pair_comb_right n hμ k hG hG, mul_sum]
  exact sum_congr rfl fun l _ => by ring

theorem pair_hankel [IsFiniteMeasure μ] (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    {k : ℤ} (hs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) :
    HankelPositive (n.pair μ k F F) := by
  intro J _ d c j
  obtain ⟨A',hA',hs',hW⟩ := comb_local n hμ hA hs hF univ c d
  have h := n.pair_nonneg hμ hA' hs' hW j
  rwa [pair_comb n hμ k hF.memLp _ _ _ _ hW.memLp] at h

theorem power_sup {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {p : ℕ} (hp : 1 ≤ p) (q i : ℕ) :
    t^p * (1-t^q)^i ≤ ((q/p:ℝ)*i)^i := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ 1-t := by linarith
  have hb : 1-t^q ≤ q*(1-t) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ t-1 by linarith) q
    rw [add_sub_cancel] at h
    linarith
  have hq : 0 ≤ 1-t^q := sub_nonneg.mpr (pow_le_one₀ h0 h1)
  have he : t^p ≤ Real.exp (-(p*(1-t))) := by
    refine (pow_le_pow_left₀ h0 (show t ≤ Real.exp (-(1-t)) by
      have := Real.add_one_le_exp (-(1-t)); linarith) p).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hf : (p*(1-t))^i * Real.exp (-(p*(1-t))) ≤ (i:ℝ)^i := by
    have h := Real.pow_div_factorial_le_exp (p*(1-t)) (by positivity) i
    rw [div_le_iff₀ (by positivity)] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    refine h.trans ?_
    rw [mul_comm]
    gcongr
    exact_mod_cast Nat.factorial_le_pow i
  calc t^p * (1-t^q)^i ≤ Real.exp (-(p*(1-t))) * (q*(1-t))^i := by gcongr
    _ = (q/p:ℝ)^i * ((p*(1-t))^i * Real.exp (-(p*(1-t)))) := by
      rw [mul_pow, mul_pow, div_pow]; field_simp
    _ ≤ (q/p:ℝ)^i * (i:ℝ)^i := by gcongr
    _ = _ := (mul_pow _ _ _).symm

theorem power_bound [IsProbabilityMeasure μ] (hμ : IsReflectionPositiveState μ)
    (hA : A.Finite) (hB : B.Finite) (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (k : ℤ)
    {p : ℕ} (hp : 1 ≤ p) (q i : ℕ) (ha : ∀ x ∈ A, n.ht x + 2*p ≤ k) (hb : ∀ x ∈ B, k ≤ n.ht x)
    (vF : variance F μ ≤ 1) (vG : variance G μ ≤ 1) :
    |Δ_[1]^[i] (fun s : ℕ => covariance F (shift ((s*q) • n.v) G) μ) 0| ≤
      1 * ((q/p:ℝ)*i)^i := by
  let F' := fun ω : Configuration S => F (ω ∘ n.mirror (k-p))
  have hF' : IsLocalL2 μ (n.mirror (k-p) '' A) F' := hF.pullback (n.mirror_preserving hμ _)
  have hAs : n.mirror (k-p) '' A ⊆ {x | k ≤ n.ht x} := by
    rintro _ ⟨x,hx,rfl⟩
    have := ha x hx
    simp only [Set.mem_ofPred_eq, n.ht_mirror]
    omega
  let c (s : ℕ) : ℝ := (-1)^(i-s) * i.choose s
  let d (s : ℕ) : ℕ := p + s*q
  let W := comb n (range (i+1)) c d G
  obtain ⟨B',hB',hBs,hW⟩ := comb_local n hμ hB hb hG (range (i+1)) c d
  have hd : Δ_[1]^[i] (fun s : ℕ => covariance F (shift ((s*q) • n.v) G) μ) 0 =
      n.pair μ k F' W 0 := by
    rw [pair_comb_right n hμ k hF'.memLp hG.memLp, fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun s _ => ?_
    have h := n.pair_reflected μ k p F (shift ((s*q) • n.v) G)
    rw [n.pair_comm hμ k (mem_shift hμ _ hG.memLp) hF'.memLp, pair_shift_right] at h
    rw [zsmul_eq_mul]
    simp only [zero_add, smul_eq_mul, mul_one, d]
    rw [h]
    simp [c]
  have hC := (n.mirror_positive hμ (k-(0:ℕ))).covariance_sq_le (n.mirror_preserving hμ _)
    (n.mirror_involutive _) (hA.image _)
    (hAs.trans fun x (hx : k ≤ n.ht x) => show k-(0:ℕ) ≤ n.ht x by simpa using hx) hB'
    (hBs.trans fun x (hx : k ≤ n.ht x) => show k-(0:ℕ) ≤ n.ht x by simpa using hx) hF' hW
  change n.pair μ k F' W 0 ^ 2 ≤ n.pair μ k F' F' 0 * n.pair μ k W W 0 at hC
  have hf : n.pair μ k F' F' 0 ≤ 1 := (n.pair_le_variance hμ k hF'.memLp 0).trans
    (((n.mirror_preserving hμ (k-p)).variance_fun_comp hF.measurable.aemeasurable).trans_le vF)
  obtain ⟨ρ,hρ⟩ := (pair_hankel n hμ hB hb hG).exists_hausdorff_measure
    ⟨variance G μ,fun j => by
      rw [abs_of_nonneg (n.pair_nonneg hμ hB hb hG j)]
      exact n.pair_le_variance hμ k hG.memLp j⟩
  set M : ℝ := ((q/p:ℝ)*i)^i
  have hM : 0 ≤ M := by unfold M; positivity
  have hw : n.pair μ k W W 0 ≤ M^2 := by
    have hI (j : ℕ) : Integrable (fun t : Set.Icc (0:ℝ) 1 => (t:ℝ)^j) ρ.toMeasure :=
      (continuous_subtypeVal.pow j).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : n.pair μ k W W 0 =
        ∫ t : Set.Icc (0:ℝ) 1, ((t:ℝ)^p * ((t:ℝ)^q-1)^i)^2 ∂ρ.toMeasure := by
      rw [pair_comb n hμ k hG.memLp _ _ _ _ hW.memLp]
      simp only [← hρ, ← integral_const_mul]
      have ht (t : Set.Icc (0:ℝ) 1) : ((t:ℝ)^p * ((t:ℝ)^q-1)^i)^2 =
          ∑ s ∈ range (i+1), ∑ l ∈ range (i+1), c s * c l * (t:ℝ)^(0 + d s + d l) := by
        have hs : (t:ℝ)^p * ((t:ℝ)^q-1)^i = ∑ s ∈ range (i+1), c s * (t:ℝ)^(d s) := by
          rw [sub_eq_add_neg, add_pow, mul_sum]
          exact sum_congr rfl fun s _ => by simp only [c, d, pow_add, pow_mul']; ring
        rw [hs, sq, sum_mul_sum]
        refine sum_congr rfl fun s _ => sum_congr rfl fun l _ => ?_
        rw [zero_add, pow_add]
        ring
      simp only [ht]
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun l _ => (hI _).const_mul _]
      exact sum_congr rfl fun s _ => (integral_finsetSum _ fun l _ => (hI _).const_mul _).symm
    rw [he]
    have hc : Continuous fun t : Set.Icc (0:ℝ) 1 => ((t:ℝ)^p * ((t:ℝ)^q-1)^i)^2 := by fun_prop
    refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (M^2)) fun t => ?_).trans ?_
    · have h := power_sup t.2.1 t.2.2 hp q i
      have h0 : 0 ≤ (t:ℝ)^p * (1-(t:ℝ)^q)^i :=
        mul_nonneg (pow_nonneg t.2.1 _)
          (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ t.2.1 t.2.2)) _)
      have he : ((t:ℝ)^p * ((t:ℝ)^q-1)^i)^2 = ((t:ℝ)^p * (1-(t:ℝ)^q)^i)^2 := by
        rw [← neg_sub (1:ℝ) ((t:ℝ)^q), neg_pow, mul_left_comm, mul_pow, ← pow_mul,
          mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul]
      simp only
      rw [he]
      exact pow_le_pow_left₀ h0 h 2
    · have hm := hρ 0
      simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at hm ⊢
      rw [hm]
      exact mul_le_of_le_one_left (sq_nonneg M)
        ((n.pair_le_variance hμ k hG.memLp 0).trans vG)
  rw [hd, one_mul]
  refine abs_le_of_sq_le_sq (hC.trans ?_) hM
  have hw0 : 0 ≤ n.pair μ k W W 0 := n.pair_nonneg hμ hB' hBs hW 0
  exact (mul_le_of_le_one_left hw0 hf).trans hw

theorem smooth_up [IsProbabilityMeasure μ] (hμ : IsReflectionPositiveState μ)
    (hA : A.Finite) (hB : B.Finite) (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (k : ℤ)
    {p : ℕ} (hp : 1 ≤ p) (q X r : ℕ) (ha : ∀ x ∈ A, n.ht x + 2*p ≤ k)
    (hb : ∀ x ∈ B, k ≤ n.ht x) (vF : variance F μ ≤ 1) (vG : variance G μ ≤ 1) :
    Smooth X r 1 (q/p) (fun s => covariance F (shift ((s*q) • n.v) G) μ) :=
  fun i _ _ => power_bound n hμ hA hB hF hG k hp q i ha hb vF vG

theorem difference_reverse {f g : ℕ → ℝ} {i : ℕ} (h : ∀ s ≤ i, f s = g (i-s)) :
    |Δ_[1]^[i] f 0| = |Δ_[1]^[i] g 0| := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, ← sum_range_reflect]
  have he : ∀ s ∈ range (i+1), ((-1:ℤ)^(i-(i+1-1-s)) * (i.choose (i+1-1-s) : ℤ)) •
      f (0+(i+1-1-s)•1) = (-1:ℝ)^i * (((-1:ℤ)^(i-s) * (i.choose s : ℤ)) • g (0+s•1)) := by
    intro s hs
    have hs' : s ≤ i := by simpa [Nat.lt_succ_iff] using hs
    have hp : (-1:ℝ)^i * (-1)^(i-s) = (-1)^s := by
      rw [← pow_add, show i+(i-s) = 2*(i-s)+s by omega, pow_add, pow_mul]; simp
    simp only [Nat.add_sub_cancel, zero_add, smul_eq_mul, mul_one, zsmul_eq_mul]
    rw [h (i-s) (Nat.sub_le _ _), show i-(i-s) = s by omega, Nat.choose_symm hs']
    push_cast
    rw [← hp]
    ring
  rw [sum_congr rfl he, ← mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem smooth_down [IsProbabilityMeasure μ] (hμ : IsReflectionPositiveState μ)
    (hA : A.Finite) (hB : B.Finite) (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (k : ℤ)
    {p : ℕ} (hp : 1 ≤ p) (q X r : ℕ) (ha : ∀ x ∈ A, k ≤ n.ht x)
    (hb : ∀ x ∈ B, n.ht x + 2*(X*q) + 2*p ≤ k) (vF : variance F μ ≤ 1) (vG : variance G μ ≤ 1) :
    Smooth X r 1 (q/p) (fun s => covariance F (shift ((s*q) • n.v) G) μ) := by
  intro i hi _
  rw [difference_reverse (g := fun s => covariance (shift ((i*q) • n.v) G)
    (shift ((s*q) • n.v) F) μ) fun s hs => ?_]
  · refine power_bound n hμ (hB.image _) hA (hG.shift_image hμ _) hF k hp q i ?_ ha
      ((var_shift hμ _ hG.memLp).trans_le vG) vF
    rintro _ ⟨x,hx,rfl⟩
    have h1 := hb x hx
    have h2 : (i*q : ℤ) ≤ X*q := by exact_mod_cast Nat.mul_le_mul_right q hi
    simp only [map_add, n.ht_nsmul_v]
    push_cast
    linarith
  · rw [← cov_shift hμ (((i-s)*q) • n.v) hF.memLp (mem_shift hμ _ hG.memLp),
      shift_shift, ← add_smul, ← add_mul, Nat.sub_add_cancel hs, covariance_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
