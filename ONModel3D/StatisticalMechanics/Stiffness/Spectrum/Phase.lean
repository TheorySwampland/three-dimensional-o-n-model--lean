module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Lower
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Variance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Slow

/-! The twist form of a homogeneous phase on a long box. Per site it is at
least the response coefficient, up to a small error. The coefficient of one
generator is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory Twist
open FixedCenter.Large.Spectrum (Table energy lift)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β r ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- A function on a finite set of sites. -/
def extend (s : Finset Site) (c : Site → ℝ) : Site →₀ ℝ :=
  Finsupp.onFinset s (fun x => if x ∈ s then c x else 0) fun x h => by
    by_contra hx
    exact h (ite_eq_right hx)

theorem extend_apply (s : Finset Site) (c : Site → ℝ) (x : Site) :
    extend s c x = if x ∈ s then c x else 0 := rfl

theorem support_extend (s : Finset Site) (c : Site → ℝ) : (extend s c).support ⊆ s :=
  Finsupp.support_onFinset_subset

theorem sum_extend (s : Finset Site) (c : Site → ℝ) {g : Site → ℝ → ℝ} (hg : ∀ x, g x 0 = 0) :
    (extend s c).sum g = ∑ x ∈ s, g x (c x) := by
  rw [Finsupp.sum_of_support_subset _ (support_extend s c) _ fun x _ => hg x]
  exact Finset.sum_congr rfl fun x hx => by rw [extend_apply, ite_eq_left hx]

/-- The twist form of a function on the bonds of one direction. -/
theorem tableForm_lift (j : Fin 3) (s : Finset Site) (c : Site → ℝ) :
    tableForm β ν T (lift j (extend s c)) =
      ∑ x ∈ s, ∑ y ∈ s, c x * c y * twist β ν T T j j (x - y) := by
  have hi : Function.Injective fun x : Site => (x, j) := fun _ _ h => congrArg Prod.fst h
  change (lift j (extend s c)).sum (fun x a => (lift j (extend s c)).sum fun y b =>
    a * b * twist β ν T T x.2 y.2 (y.1 - x.1)) = _
  rw [lift, Finsupp.sum_mapDomain_index_inj hi]
  simp only [Finsupp.sum_mapDomain_index_inj hi]
  rw [sum_extend _ _ fun x => by simp only [zero_mul, Finsupp.sum, Finset.sum_const_zero]]
  rw [Finset.sum_comm' (s := s) (t := fun _ => s) (t' := s) (s' := fun _ => s) (by tauto)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_extend _ _ fun y => by simp only [mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem isPositive_twist (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (j : Fin 3) :
    IsPositive (twist β ν T T j j) := fun s c => by
  rw [← tableForm_lift]
  exact tableForm_nonneg hβ hν hT _

theorem hasSymbol_diagonal (h : HasResponse β ν T T r) : ∃ F : Momentum → ℂ,
    HasSymbol (twist β ν T T 0 0) 0 F ∧
      Tendsto (fun k => F k - (r * (1 - k 0 * k 0 / momentumSq k) : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨F, hF, hr⟩ := h 0 0
  have h0 : (Pi.single 0 1 - Pi.single 0 1 : Momentum) / 2 = 0 := by
    funext i
    simp
  rw [h0] at hF
  exact ⟨F, hF, by simpa only [ite_true] using hr⟩

/-- The response coefficient of one skew generator is nonnegative. -/
theorem response_nonneg (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (h : HasResponse β ν T T r) : 0 ≤ r := by
  obtain ⟨F, hF, hr⟩ := hasSymbol_diagonal h
  by_contra! hn
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hr (-r) (neg_pos.mpr hn)))
  let t := min (δ / 2) 1
  have ht : 0 < t := lt_min (by positivity) one_pos
  let k : Momentum := Pi.single 1 t
  have hk0 : k ≠ 0 := fun he => ht.ne' (by simpa [k] using congrFun he 1)
  have hz : k 0 = 0 := by simp [k]
  have hn : ‖k‖ = t := by rw [Pi.norm_single, Real.norm_of_nonneg ht.le]
  have h1 := hd (y := k) (by
    rw [dist_zero_right, hn]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)) hk0
  rw [dist_zero_right, hz, zero_mul, zero_div, sub_zero, mul_one] at h1
  have hi : k ∈ interior (Ward.cube 3) := by
    rw [Ward.interior_cube]
    intro i _
    have h2 : |k i| ≤ 1 := (norm_le_pi_norm k i).trans (hn.le.trans (min_le_right _ _))
    have h3 := abs_le.mp h2
    constructor <;> linarith only [h3.1, h3.2, Real.pi_gt_three]
  have h2 := (isPositive_twist hβ hν hT 0).symbol_nonneg hF hi hk0
  have h3 := (Complex.abs_re_le_norm _).trans_lt h1
  rw [Complex.sub_re, Complex.ofReal_re] at h3
  linarith only [h2, (abs_lt.mp h3).2]

/-- The unit table on the first bonds of a long box. -/
def boxTable (T l : ℕ) : Site →₀ ℝ := extend (box (lengths T l)) fun _ => 1

theorem energy_boxTable (T l : ℕ) : energy (boxTable T l) = T * (l:ℝ) ^ 2 := by
  rw [energy, boxTable, sum_extend (g := fun _ x => x ^ 2) _ _ fun _ => zero_pow two_ne_zero,
    one_pow, Finset.sum_const,
    card_box, Fin.prod_univ_three, nsmul_eq_mul, mul_one]
  change ((T * l * l : ℕ) : ℝ) = _
  push_cast
  ring

/-- The twist form of a phase on a wide box which is much longer in the first
direction is at least the response coefficient per site. -/
theorem box_response (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (h : HasResponse β ν T T r) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ L : ℕ, 0 < L ∧ ∀ l t : ℕ, L ≤ l → A * l ≤ t →
      (r - ε) * (t * l ^ 2) ≤ tableForm β ν T (lift 0 (boxTable t l)) := by
  obtain ⟨F, hF, hr⟩ := hasSymbol_diagonal h
  obtain ⟨A, hA, L, hL, hb⟩ := box_lower (isPositive_twist hβ hν hT 0) hF hr hε
  refine ⟨A, hA, L, hL, fun l t hl ht => (hb l t hl ht).trans_eq ?_⟩
  rw [boxTable, tableForm_lift]
  simp only [one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
