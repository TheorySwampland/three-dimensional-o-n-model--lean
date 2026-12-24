module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Copy
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The one-step kernel of a layered graph and its imaginary rotation. The
energy inside a layer is divided equally between its two sides,
center-plane/tilt-cost.md, lines 38–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {B E : Type} [Fintype B] [Fintype E]


theorem inner_mem (s t : Spin N) : |⟪s.val, t.val⟫_ℝ| ≤ 1 := by
  have h := abs_real_inner_le_norm s.val t.val
  rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h

theorem contact_comm (i j : Fin N) (s t : Spin N) : contact i j s t = contact i j t s := by
  unfold contact
  ring

theorem wedge_comm (i j : Fin N) (s t : Spin N) : wedge i j s t = -wedge i j t s := by
  unfold wedge
  ring

theorem edge_conj (i j : Fin N) (a : ℝ) (s t : Spin N) : edge i j a t s = conj (edge i j a s t) := by
  simp only [edge, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [contact_comm i j t s, wedge_comm i j t s, real_inner_comm]
  push_cast
  ring

theorem contact_le (h : i ≠ j) (s t : Spin N) : |contact i j s t| ≤ 1 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  have hs (s : Spin N) : s.val i^2 + s.val j^2 ≤ 1 := by
    have h0 := real_inner_self_eq_norm_sq s.val
    rw [norm_eq_of_mem_sphere, one_pow, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj] at h0
    simp only [star_trivial] at h0
    have h1 : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, s.val k * s.val k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith only [h0, h1, sq (s.val i), sq (s.val j)]
  unfold contact
  rw [abs_le]
  constructor <;> linarith only [hs s, hs t, sq_nonneg (s.val i - t.val i),
    sq_nonneg (s.val i + t.val i), sq_nonneg (s.val j - t.val j), sq_nonneg (s.val j + t.val j)]

theorem edge_re_le (h : i ≠ j) (a : ℝ) (s t : Spin N) : (edge i j a s t).re ≤ Real.cosh a := by
  have he : (edge i j a s t).re = ⟪s.val, t.val⟫_ℝ + (Real.cosh a - 1) * contact i j s t := by
    simp [edge]
  have h1 := (abs_le.mp (inner_mem s t)).2
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (contact_le h s t)).2
    (sub_nonneg.mpr (Real.one_le_cosh a))
  rw [he]
  linarith only [h1, h2]

theorem continuous_edge (i j : Fin N) (a : ℝ) :
    Continuous fun p : Spin N × Spin N => edge i j a p.1 p.2 := by
  have hc (k : Fin N) : Continuous fun s : Spin N => s.val k :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal
  have hi : Continuous fun p : Spin N × Spin N => ⟪p.1.val, p.2.val⟫_ℝ :=
    (continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd)
  have h1 (k l : Fin N) : Continuous fun p : Spin N × Spin N => p.1.val k * p.2.val l :=
    ((hc k).comp continuous_fst).mul ((hc l).comp continuous_snd)
  exact (Complex.continuous_ofReal.comp (hi.add (continuous_const.mul
    ((h1 i i).add (h1 j j))))).add (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul ((h1 i j).sub (h1 j i)))))

variable (u v : E → B)

/-- The energy inside one layer. -/
def lateral (x : B → Spin N) : ℝ := ∑ e, ⟪(x (u e)).val, (x (v e)).val⟫_ℝ

omit [Fintype B] in
theorem continuous_lateral : Continuous (lateral (N := N) u v) :=
  continuous_finsetSum _ fun e _ => (continuous_subtypeVal.comp (continuous_apply (u e))).inner
    (continuous_subtypeVal.comp (continuous_apply (v e)))

omit [Fintype B] in
theorem lateral_mem (x : B → Spin N) : |lateral u v x| ≤ Fintype.card E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ =>
    inner_mem _ _).trans_eq ?_)
  simp

/-- The energy between two layers after an imaginary rotation. -/
def vertical (i j : Fin N) (a : ℝ) (x y : B → Spin N) : ℂ := ∑ b, edge i j a (x b) (y b)

theorem vertical_re_le (h : i ≠ j) (a : ℝ) (x y : B → Spin N) :
    (vertical i j a x y).re ≤ Fintype.card B * Real.cosh a := by
  rw [vertical, Complex.re_sum]
  refine (Finset.sum_le_sum fun b _ => edge_re_le h a _ _).trans_eq ?_
  simp

theorem continuous_vertical (i j : Fin N) (a : ℝ) :
    Continuous fun p : (B → Spin N) × (B → Spin N) => vertical i j a p.1 p.2 := by
  unfold vertical
  refine continuous_finsetSum _ fun b _ => ?_
  have hb : Continuous fun p : (B → Spin N) × (B → Spin N) => (p.1 b, p.2 b) :=
    ((continuous_apply b).comp continuous_fst).prodMk ((continuous_apply b).comp continuous_snd)
  exact Continuous.comp (g := fun p : Spin N × Spin N => edge i j a p.1 p.2)
    (continuous_edge i j a) hb

variable (i j) (β : ℝ)

/-- The rotated one-step kernel. -/
def rotated (a : ℝ) : C((B → Spin N) × (B → Spin N), ℂ) :=
  ⟨fun p => Complex.exp ((β / 2 * lateral u v p.1 + β / 2 * lateral u v p.2 : ℝ) +
      β * vertical i j a p.1 p.2),
    ((Complex.continuous_ofReal.comp ((continuous_const.mul ((continuous_lateral u v).comp
      continuous_fst)).add (continuous_const.mul ((continuous_lateral u v).comp
        continuous_snd)))).add (continuous_const.mul (continuous_vertical i j a))).cexp⟩

/-- The real one-step kernel. -/
def step : C((B → Spin N) × (B → Spin N), ℝ) :=
  ⟨fun p => Real.exp (β / 2 * lateral u v p.1 + β / 2 * lateral u v p.2 +
      β * ∑ b, ⟪(p.1 b).val, (p.2 b).val⟫_ℝ),
    (((continuous_const.mul ((continuous_lateral u v).comp continuous_fst)).add
      (continuous_const.mul ((continuous_lateral u v).comp continuous_snd))).add
        (continuous_const.mul (continuous_finsetSum _ fun b _ =>
          ((continuous_subtypeVal.comp ((continuous_apply b).comp continuous_fst)).inner
            (continuous_subtypeVal.comp ((continuous_apply b).comp continuous_snd)))))).rexp⟩

theorem rotated_zero (p : (B → Spin N) × (B → Spin N)) :
    rotated i j u v β 0 p = (step u v β p : ℂ) := by
  change Complex.exp _ = ((Real.exp _ : ℝ) : ℂ)
  simp only [vertical, edge_zero, Complex.ofReal_exp]
  push_cast
  rfl

theorem hermitian_rotated (a : ℝ) : Hermitian (rotated (N := N) i j u v β a) := by
  intro x y
  change Complex.exp _ = conj (Complex.exp _)
  rw [← Complex.exp_conj]
  simp only [map_add, map_mul, Complex.conj_ofReal, vertical, map_sum, ← edge_conj]
  rw [add_comm (β / 2 * lateral u v y)]

theorem hermitian_step : Hermitian (step (N := N) u v β) := by
  intro x y
  rw [conj_trivial]
  change Real.exp _ = Real.exp _
  rw [add_comm (β / 2 * lateral u v y)]
  simp only [real_inner_comm]

variable {β}

theorem step_bounds (hβ : 0 ≤ β) (p : (B → Spin N) × (B → Spin N)) :
    Real.exp (-(β * (Fintype.card E + Fintype.card B))) ≤ step u v β p ∧
      step u v β p ≤ Real.exp (β * (Fintype.card E + Fintype.card B)) := by
  have h1 := abs_le.mp (lateral_mem u v p.1)
  have h2 := abs_le.mp (lateral_mem u v p.2)
  have h3 : |∑ b, ⟪(p.1 b).val, (p.2 b).val⟫_ℝ| ≤ Fintype.card B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ =>
      inner_mem _ _).trans_eq ?_)
    simp
  have h4 := abs_le.mp h3
  have hh (x y : ℝ) (h : x ≤ y) := mul_le_mul_of_nonneg_left h hβ
  constructor <;> refine Real.exp_le_exp.mpr ?_ <;>
    linarith only [hh _ _ h1.1, hh _ _ h1.2, hh _ _ h2.1, hh _ _ h2.2, hh _ _ h4.1, hh _ _ h4.2]

theorem norm_rotated_le (h : i ≠ j) (hβ : 0 ≤ β) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1)
    (p : (B → Spin N) × (B → Spin N)) :
    ‖rotated i j u v β a p‖ ≤ Real.exp (β * (Fintype.card E + 2 * Fintype.card B)) := by
  change ‖Complex.exp _‖ ≤ _
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have h1 := (abs_le.mp (lateral_mem u v p.1)).2
  have h2 := (abs_le.mp (lateral_mem u v p.2)).2
  have h3 := vertical_re_le h a p.1 p.2
  have h4 : Real.cosh a ≤ 2 := by
    have h5 : Real.cosh a ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by
      rwa [abs_of_nonneg h0, abs_one])
    rw [Real.cosh_eq 1] at h5
    have h6 := Real.exp_one_lt_d9
    have h7 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [h5, h6, h7]
  have h8 := h3.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  have hh (x y : ℝ) (h : x ≤ y) := mul_le_mul_of_nonneg_left h hβ
  linarith only [hh _ _ h1, hh _ _ h2, hh _ _ h8]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
