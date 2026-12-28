module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Positivity

/-! Exponential bounds at neighboring depths, the moving coefficients at
the actual depth, and two comparisons on identical last rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {l : Filter ι}
    {y : ι → E} {a w : ι → ℝ} {k N M : ℕ}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T}
    {cut : ℕ → ι → T →L[ℝ] T} {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

/-- Bounds available from the two depths. At common depth the coefficient
of the window length is fixed before specifying the degree. The positive
coefficient of the depth can be taken arbitrarily small after that. -/
structure Estimate (l : Filter ι) (a : ι → ℝ)
    (raw : ι → FormalMultilinearSeries ℝ E T) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop where
  bounded : BoundedCoeff l raw
  continuous : ∀ B, cut B =O[l] fun _ => (1:ℝ)
  stationary : Reserve l a (fun B s => cut B s (Z s) - Z s)
  exterior : ∀ i, Reserve l a (fun B s => restrict (cut B) raw s i - raw s i)
  growth : ∀ B, ∃ C : ℝ, ∀ᶠ D in atTop, ∀ i, ∀ ε > (0:ℝ),
    (fun s => layer B D s i) =O[l] fun s => exp (C * window a s + ε * depth a D s)
  adjacent : ∀ B i, Adjacent l a (fun D s => layer B D s i)
    (fun s => restrict (cut B) raw s i)

/-- The loss exponent depends only on the graph cutoff. It can therefore
be used to choose the intermediate polynomial degree before the depth. -/
theorem Estimate.coarse (h : Estimate l a raw Z cut layer) (ha : PositiveScale l a)
    (B : ℕ) : ∃ b, ∀ᶠ D in atTop, Coarse l a b (layer B D) := by
  obtain ⟨C, hc⟩ := h.growth B
  obtain ⟨b, hb⟩ := exists_nat_gt (C+1)
  refine ⟨b, ?_⟩
  filter_upwards [hc] with D hD
  intro i
  let ε := ((D:ℝ) + 1)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K, hK, hk⟩ := (hD i ε hε).exists_pos
  have hg : ∀ᶠ s in l, C * window a s + ε * depth a D s ≤ b * window a s := by
    filter_upwards [ha.large, ha.upper_depth D] with s hs hd
    apply le_trans _ (mul_le_mul_of_nonneg_right hb.le (zero_le_one.trans hs))
    rw [add_mul, one_mul]
    apply add_le_add_right
    unfold ε
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < D + 1)]
    exact hd
  refine ⟨K * exp b, by positivity, ?_⟩
  filter_upwards [ha.pos, ha.growth b hg, hk.bound] with s hs hu hl
  rw [Real.norm_of_nonneg (exp_pos _).le] at hl
  exact (mul_le_mul_of_nonneg_right hl (pow_nonneg hs.le b)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hK.le)

theorem Estimate.depth_bounds (h : Estimate l a raw Z cut layer) (ha : PositiveScale l a) :
    Depth l a raw Z cut layer where
  bounded := h.bounded
  continuous := h.continuous
  stationary := h.stationary.accurate ha
  exterior i := (h.exterior i).accurate ha
  coarse := h.coarse ha
  refine B i := (h.adjacent B i).accurate ha

/-- The common prediction at the last rings has two comparisons. First
recover the stationary table exponentially in depth. Then compare with
the actual expansion to arbitrary accuracy at that fixed depth multiple.
C includes the cutting, template and table weight costs. -/
def Prediction (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop :=
  ∀ B, ∃ C : ℝ, ∃ c > (0:ℝ), ∀ᶠ D in atTop, ∃ u : ι → T,
    ((fun s => u s - cut B s (Z s)) =O[l]
      fun s => exp (C * window a s - c * depth a D s)) ∧
    ∀ A : ℕ, ∀ᶠ m in atTop, (fun s => jet (layer B D) m y s - u s) =O[l]
      fun s => exp (C * window a s) * a s ^ A

theorem Prediction.substitution (h : Prediction l y a Z cut layer) (ha : PositiveScale l a) :
    Substitution l y a Z cut layer := by
  intro B R
  obtain ⟨C, c, hc, hd⟩ := h B
  obtain ⟨b, hb⟩ := exists_nat_gt C
  filter_upwards [hd, ha.gain hc C R] with D hD hR
  obtain ⟨u, hu, hm⟩ := hD
  have hcost := ha.pay hb.le R (isBigO_refl (fun s => a s ^ (b+R)) l)
  filter_upwards [hm (b+R)] with m hs
  have he := hs.trans (hcost.congr' (by
    filter_upwards [ha.pos] with s hp
    rw [Real.norm_of_nonneg (pow_nonneg hp.le _)]) EventuallyEq.rfl)
  exact (he.add (hu.trans hR)).congr_left fun _ => sub_add_sub_cancel _ _ _

/-- The raw table half of the letter estimate. -/
theorem Estimate.raw_bound (h : Estimate l (scale y w M) raw Z cut layer)
    (hp : Prediction l y (scale y w M) Z cut layer) (hs : Small l y w)
    (hw : ∀ᶠ s in l, 0 < w s) (hM : N ≤ M) (hN : 0 < N) (k : ℕ) :
    (fun s => jet raw k y s - Z s) =O[l] error y w k N := by
  have ha := hs.positive hw (hN.trans_le hM)
  exact (h.depth_bounds ha).evaluate (hp.substitution ha) hs hM hN k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
