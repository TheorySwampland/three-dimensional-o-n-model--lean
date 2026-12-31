module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Row
import Mathlib.Tactic.FieldSimp

/-! Cost of the normalized remote covariance. At fixed mesh it is
enough to test the averaged near observable against finitely many
differences of the far window. This does not require the unsmoothed
observable to have any translation regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Synchronous
open scoped InnerProductSpace

variable {μ : State} {R : Row (Space μ)} {k n : ℕ} {X Y : Reading}
  {test : Space μ → Prop} {K C H d A : ℝ} {L : List Site}

theorem abs_pairing_le_of_fixed (hf : R.P k (read μ Y) = read μ Y) :
    |cov μ X Y| ≤ ‖R.P k (centered μ X)‖ * ‖read μ Y‖ := by
  rw [cov_inner,← show ⟪R.P k (centered μ X),read μ Y⟫_ℝ = ⟪centered μ X,read μ Y⟫_ℝ by
    rw [R.symmetric,hf]]
  exact abs_real_inner_le_norm ..

/-- A local cost `A` controls all the partial averages after centering.
For the local moment estimate `A` is the given free-graph norm. -/
def Admissible (μ : State) (test : Space μ → Prop) (L : List Site) (n : ℕ)
    (X : Reading) (A : ℝ) : Prop :=
  ∀ U, Smooth n (L.map translation) X U → ∀ a : ℝ, A < a → test (a⁻¹ • centered μ U)

/-- Only the far-side trials must be supported outside the final ball. -/
def Remote (μ : State) (R : Row (Space μ)) (k : ℕ) (L : List Site) (n : ℕ)
    (Y : Reading) (C : ℝ) : Prop :=
  ∀ Z, Trial n (L.map translation) Y Z →
    R.P k (read μ Z) = read μ Z ∧ ‖read μ Z‖ ≤ C

theorem Admissible.projection (h : Admissible μ test L n X A) (ha : 0 ≤ A)
    (hp : 0 < K) (hd : 0 < R.D k)
    (hb : ∀ V, test V → ‖R.P k V‖ ≤ K * R.D k)
    {U : Reading} (hu : Smooth n (L.map translation) X U) :
    ‖R.P k (centered μ U)‖ ≤ A * (K * R.D k) := by
  apply (div_le_iff₀ (mul_pos hp hd)).mp
  refine le_of_forall_gt_imp_ge_of_dense fun a ha' => ?_
  have hx := ha.trans_lt ha'
  have hm := hb _ (h U hu a ha')
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),
    inv_mul_le_iff₀ hx] at hm
  exact (div_le_iff₀ (mul_pos hp hd)).mpr hm

theorem Admissible.covariance (h : Admissible μ test L n X A) (ha : 0 ≤ A)
    (ht : IsTranslationInvariant μ) (hn : 0 < n)
    (hp : 0 < K) (hd : 0 < R.D k)
    (hb : ∀ V, test V → ‖R.P k V‖ ≤ K * R.D k)
    (hy : Remote μ R k L n Y C) :
    |cov μ X Y| ≤ (2:ℝ)^L.length * (A * (K * R.D k) * C) := by
  have hl : ∀ p ∈ L.map translation, p.linked (pairing μ) := by
    intro p h₁
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h₁
    exact translation_linked ht a
  rw [← List.length_map (f := translation)]
  refine averaging (X := X) (Y := Y) hn hl ?_
  intro U Z hu hz
  obtain ⟨hf,hc⟩ := hy Z hz
  exact (abs_pairing_le_of_fixed (X := U) hf).trans
    (mul_le_mul (h.projection ha hp hd hb hu) hc (norm_nonneg _)
      (mul_nonneg ha (mul_pos hp hd).le))

theorem Admissible.bound (h : Admissible μ test L n X A) (ha : 0 ≤ A)
    (ht : IsTranslationInvariant μ) (hn : 0 < n)
    (hp : 0 < K) (hd : 0 < R.D k)
    (hb : ∀ V, test V → ‖R.P k V‖ ≤ K * R.D k)
    (hy : Remote μ R k L n Y C) (hc : 0 ≤ C)
    (hd' : 0 < d) (hh : d * R.D k ≤ H) :
    |cov μ X Y / H| ≤ ((2:ℝ)^L.length * K / d) * C * A := by
  have hH := (mul_pos hd' hd).trans_le hh
  rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
  refine (h.covariance ha ht hn hp hd hb hy).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by field_simp)

theorem move_covariance (ht : IsTranslationInvariant μ) (z : Site) (X Y : Reading) :
    cov μ (moveBy z X) Y - cov μ X Y = cov μ X (moveBy (-z) Y - Y) := by
  have he : cov μ (moveBy z X) Y = cov μ X (moveBy (-z) Y) := translation_linked ht z X Y
  rw [he]
  exact (map_sub (pairing μ X) (moveBy (-z) Y) Y).symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
