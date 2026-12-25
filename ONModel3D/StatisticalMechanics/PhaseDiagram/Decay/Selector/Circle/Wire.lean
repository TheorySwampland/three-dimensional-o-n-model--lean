module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Stable

/-! Means of labels whose colour vectors have nonnegative bilinear products: they are
nonnegative, and they vanish for an odd number of labels. The null vectors `e i + I f` are
of this kind. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge
open MvPolynomial (X C)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {s : Finset ι} {σ : Equiv.Perm ι}

/-- The bilinear product of two vectors `e i + I f`. -/
def skew (i : Fin N) (f g : Fin N → ℝ) : ℝ := 1 - ∑ a ∈ Finset.univ.erase i, f a * g a

theorem null_dot (i : Fin N) (f g : Fin N → ℝ) : null i f ⬝ᵥ null i g = (skew i f g : ℂ) := by
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), skew]
  have h : ∑ a ∈ Finset.univ.erase i, null i f a * null i g a =
      ∑ a ∈ Finset.univ.erase i, -((f a * g a : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [null, ite_eq_right (Finset.ne_of_mem_erase ha)]
    push_cast
    linear_combination ((f a : ℂ) * g a) * Complex.I_sq
  rw [h, Finset.sum_neg_distrib]
  simp [null, sub_eq_add_neg]

theorem skew_bounds {f g : Fin N → ℝ} (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 ≤ 1) : 0 ≤ skew i f g ∧ skew i f g ≤ 2 := by
  have h1 : ∀ s : ℝ, s ^ 2 = 1 → s * ∑ a ∈ Finset.univ.erase i, f a * g a ≤ 1 := fun s hs => by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ a ∈ Finset.univ.erase i, (f a ^ 2 + g a ^ 2) / 2 := Finset.sum_le_sum fun a _ => by
          nlinarith [sq_nonneg (s * f a - g a), congrArg (· * f a ^ 2) hs]
      _ ≤ 1 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          linarith
  have h2 := h1 1 (by norm_num)
  have h3 := h1 (-1) (by norm_num)
  rw [skew]
  constructor <;> linarith

/-- The mean of labels at the sites `x` with the bilinear products `r`. -/
def wire (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (r : ι → ι → ℝ) (x : ι → I)
    (s : Finset ι) : ℝ :=
  (∑ σ ∈ matchings s, edgeProd (fun k l => r k l / 2) σ * bond u v hJ i j x s σ 1) /
    (vacancy (graph u v J hJ) i j 1).toReal

theorem mom_legs (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : ι → ι → ℝ} {w : ι → Fin N → ℂ}
    (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) (x : ι → I) (s : Finset ι) :
    mom u v J (legs w x s) 1 = (wire u v hJ i j r x s : ℂ) := by
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
  have h1 := (wick_bound (u := u) (v := v) h hJ x s (q := 1) (fun _ => one_pos) le_rfl).2 w
  rw [full] at h1
  refine mul_left_cancel₀ hz (h1.trans ?_)
  rw [wire, Complex.ofReal_div, mul_div_cancel₀ _ hz, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_mul]
  refine congrArg (· * _) ?_
  simp only [edgeProd, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [half, hw]
  push_cast
  ring

theorem wire_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : ι → ι → ℝ} (hr : ∀ k l, 0 ≤ r k l)
    (x : ι → I) (s : Finset ι) : 0 ≤ wire u v hJ i j r x s :=
  div_nonneg (Finset.sum_nonneg fun σ hσ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (hr _ _) zero_le_two)
      ((wick_bound (u := u) (v := v) h hJ x s (q := 1) (fun _ => one_pos) le_rfl).1 σ hσ).1)
    ENNReal.toReal_nonneg

theorem matchings_odd (hs : Odd s.card) : matchings s = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have h3 : (s.card : ZMod 2) = 0 := by
    have h4 : ∑ _k ∈ s, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun k _ => σ k) (fun _ _ => by decide) ?_ ?_ fun k _ => h1 k
      · exact fun k hk _ => (h2 k).mpr hk
      · exact fun k hk => (h2 _).mp fun h => (h2 k).mpr hk (σ.injective h)
    rwa [Finset.sum_const, nsmul_one] at h4
  rw [ZMod.natCast_eq_zero_iff_even] at h3
  exact Nat.not_even_iff_odd.mpr hs h3

theorem wire_odd (hJ : ∀ e, 0 ≤ J e) (r : ι → ι → ℝ) (x : ι → I) (hs : Odd s.card) :
    wire u v hJ i j r x s = 0 := by
  rw [wire, matchings_odd hs, Finset.sum_empty, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
