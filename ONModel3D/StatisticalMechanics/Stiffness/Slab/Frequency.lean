module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Current
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The curvature of the lowest wave in time on a periodic prism. The wave is a
difference of site profiles, so its curvature is read from the transverse
kernel. The constant rotation differs by the current correlations at the same
frequency, continuity/density-energy.md, equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LeeYang
open FixedCenter.Large (prismMap uniform contact wedge curvature)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L M : ℕ} [NeZero L] [NeZero M]


/-- The lowest frequency. -/
def lowest (L : ℕ) : ℝ := 2 * Real.pi / L

/-- The even part of the lowest wave. -/
def evenWave (a : ZMod L) : ℝ := Real.cos (lowest L * a.valMinAbs)

/-- The odd part of the lowest wave. -/
def oddWave (a : ZMod L) : ℝ := Real.sin (lowest L * a.valMinAbs)

theorem wave_int (m : ℤ) : evenWave (m : ZMod L) = Real.cos (lowest L * m) ∧
    oddWave (m : ZMod L) = Real.sin (lowest L * m) := by
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  obtain ⟨q, hq⟩ : (L : ℤ) ∣ ((m : ZMod L).valMinAbs - m) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.coe_valMinAbs]
  have h1 : lowest L * ((m : ZMod L).valMinAbs : ℝ) = lowest L * m + q * (2 * Real.pi) := by
    have h2 : (((m : ZMod L).valMinAbs : ℤ) : ℝ) = m + L * q := by
      exact_mod_cast (by linarith only [hq] : (m : ZMod L).valMinAbs = m + L * q)
    rw [h2, lowest]
    field_simp
  rw [evenWave, oddWave, h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

theorem wave_add (a b : ZMod L) :
    evenWave (a + b) = evenWave a * evenWave b - oddWave a * oddWave b ∧
      oddWave (a + b) = oddWave a * evenWave b + evenWave a * oddWave b := by
  have h1 := wave_int (L := L) (a.valMinAbs + b.valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h1
  rw [h1.1, h1.2]
  push_cast
  rw [mul_add, Real.cos_add, Real.sin_add]
  exact ⟨rfl, rfl⟩

omit [NeZero L] in
theorem wave_sq (a : ZMod L) : evenWave a^2 + oddWave a^2 = 1 := Real.cos_sq_add_sin_sq _

theorem wave_sub (a b : ZMod L) : evenWave (b - a) = evenWave a * evenWave b + oddWave a * oddWave b := by
  have h1 := (wave_add a (b - a)).1
  have h2 := (wave_add a (b - a)).2
  rw [add_sub_cancel] at h1 h2
  rw [h1, h2]
  linear_combination -(evenWave (b - a)) * wave_sq a

omit [NeZero L] [NeZero M] in
/-- A table which lives on the time edges. -/
theorem sum_edges (F : (ZMod L × Plate M) × Fin 3 → ℝ) [NeZero L] [NeZero M]
    (hF : ∀ x d, d ≠ 0 → F (x,d) = 0) : ∑ e, F e = ∑ x, F (x,0) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_three, hF x 1 (by decide), hF x 2 (by decide), add_zero, add_zero]

/-- The curvature of a table on the time edges in terms of contacts and currents. -/
theorem time_curvature (a : (ZMod L × Plate M) × Fin 3 → ℝ) (ha : ∀ x d, d ≠ 0 → a (x,d) = 0) :
    curvature Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) i j
        (prismAct i β h L M) a =
      β * contactMean i j β h L M * ∑ x, a (x,0)^2 -
        β^2 * ∑ x, ∑ y, a (x,0) * a (y,0) * currentMean i j β h L M (y - x) := by
  have hH := continuous_act (N := N) i Prod.fst (FixedCenter.Large.target (prismMap L M))
    (fun _ => β) fun _ => h
  have ht (x : ZMod L × Plate M) : FixedCenter.Large.target (prismMap L M) (x,0) = later x :=
    target_time x.1 x.2
  have h1 (σ : ZMod L × Plate M → Spin N) : FixedCenter.Large.cost Prod.fst
      (FixedCenter.Large.target (prismMap L M)) (fun _ => β) i j a σ =
        ∑ x, β * a (x,0)^2 * contact i j (σ x) (σ (later x)) := by
    rw [FixedCenter.Large.cost, sum_edges _ fun x d hd => by simp [ha x d hd]]
    simp only [ht]
  have h2 (σ : ZMod L × Plate M → Spin N) : (FixedCenter.Large.flow Prod.fst
      (FixedCenter.Large.target (prismMap L M)) (fun _ => β) i j a σ)^2 =
        ∑ x, ∑ y, β^2 * (a (x,0) * a (y,0)) * (wedge i j (σ x) (σ (later x)) *
          wedge i j (σ y) (σ (later y))) := by
    rw [FixedCenter.Large.flow, sum_edges _ fun x d hd => by simp [ha x d hd], sq,
      Finset.sum_mul_sum]
    simp only [ht]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h3 := ExternalField.Decay.mean_combine hH (fun x : ZMod L × Plate M => β * a (x,0)^2)
    (fun _ => 0) (fun x σ => contact i j (σ x) (σ (later x)))
    (fun x σ => contact i j (σ x) (σ (later x)))
    (fun x => continuous_contact_at x (later x)) (fun x => continuous_contact_at x (later x))
  have h4 := mean_double (K := ZMod L × Plate M) hH
    (F := fun x y σ => wedge i j (σ x) (σ (later x)) * wedge i j (σ y) (σ (later y)))
    (fun x y => (continuous_wedge_at x (later x)).mul (continuous_wedge_at y (later y)))
    fun x y => β^2 * (a (x,0) * a (y,0))
  simp only [zero_mul, add_zero] at h3
  refine congrArg₂ (· - ·) ((congrArg (mean _) (funext h1)).trans (h3.trans ?_))
    ((congrArg (mean _) (funext h2)).trans (h4.trans ?_))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show mean (act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) fun _ => h)
      (fun σ => contact i j (σ x) (σ (later x))) = _ from mean_contact_later (N := N) x]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show mean (act i Prod.fst (FixedCenter.Large.target (prismMap L M)) (fun _ => β) fun _ => h)
      (fun σ => wedge i j (σ x) (σ (later x)) * wedge i j (σ y) (σ (later y))) = _ from
        mean_current_later (N := N) x y]
    ring

theorem sum_differences (F : ZMod L × Plate M → ℝ) :
    ∑ x : ZMod L × Plate M, ∑ y, F (y - x) = (L * (M:ℝ)^2) * ∑ z, F z := by
  have h1 (x : ZMod L × Plate M) : ∑ y, F (y - x) = ∑ z, F z :=
    Equiv.sum_comp (Equiv.subRight x) F
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The curvature of the constant rotation per site. -/
theorem fieldCurvature_eq : fieldCurvature (N := N) β i j h L M = (L * (M:ℝ)^2) *
    (β * contactMean i j β h L M - β^2 * ∑ z, currentMean i j β h L M z) := by
  rw [fieldCurvature, time_curvature _ fun x d hd => by simp [uniform, hd]]
  simp only [uniform, ite_true, one_pow, one_mul, sum_differences]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The curvature at the lowest frequency per site. -/
theorem wave_curvature (hij : i ≠ j) :
    2 * (1 - evenWave (1 : ZMod L)) * (β * contactMean (N := N) i j β h L M -
        β^2 * ∑ z : ZMod L × Plate M, evenWave z.1 * currentMean i j β h L M z) =
      h^2 * ∑ z : ZMod L × Plate M, (1 - evenWave z.1) *
        torusKernel (N := N) i j β h (prismMap L M) z := by
  classical
  let v := FixedCenter.Large.target (prismMap L M)
  let a (g : ZMod L → ℝ) (e : (ZMod L × Plate M) × Fin 3) : ℝ := g (v e).1 - g e.1.1
  have hv (x : ZMod L × Plate M) : (v (x,0)).1 = x.1 + 1 :=
    congrArg Prod.fst (target_time x.1 x.2)
  have hv' (x : ZMod L × Plate M) (d : Fin 3) (hd : d ≠ 0) : (v (x,d)).1 = x.1 := by
    rw [show v (x,d) = (x.1,x.2+lateral d) from target_lateral x.1 x.2 hd]
  have h1 (g : ZMod L → ℝ) := time_curvature (N := N) (i := i) (j := j) (β := β) (h := h) (a g)
    fun x d hd => by simp only [a, hv' x d hd, sub_self]
  have h2 (g : ZMod L → ℝ) := profile_curvature (N := N) (u := Prod.fst) (v := v)
    (J := fun _ => β) (h := fun _ => h) hij fun x : ZMod L × Plate M => g x.1
  have h3 (g : ZMod L → ℝ) : 2 * (β * contactMean (N := N) i j β h L M * ∑ x : ZMod L × Plate M,
      (g (x.1+1) - g x.1)^2 - β^2 * ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M,
        (g (x.1+1) - g x.1) * (g (y.1+1) - g y.1) * currentMean i j β h L M (y - x)) =
      ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M, h * h * (g x.1 - g y.1)^2 *
        torusKernel (N := N) i j β h (prismMap L M) (y - x) := by
    have h4 := h1 g
    simp only [a, hv] at h4
    rw [← h4]
    refine (h2 g).trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    rw [kernel_shift]
  have hc := h3 evenWave
  have hs := h3 oddWave
  let q := evenWave (1 : ZMod L)
  have e1 (x y : ZMod L) : (evenWave (x+1) - evenWave x) * (evenWave (y+1) - evenWave y) +
      (oddWave (x+1) - oddWave x) * (oddWave (y+1) - oddWave y) = 2 * (1 - q) * evenWave (y - x) := by
    rw [(wave_add x 1).1, (wave_add x 1).2, (wave_add y 1).1, (wave_add y 1).2, wave_sub]
    linear_combination (evenWave x * evenWave y + oddWave x * oddWave y) * wave_sq (1 : ZMod L)
  have e0 : evenWave (0 : ZMod L) = 1 := by simp [evenWave]
  have e2 (x : ZMod L) : (evenWave (x+1) - evenWave x)^2 + (oddWave (x+1) - oddWave x)^2 =
      2 * (1 - q) := by
    have h5 := e1 x x
    rw [sub_self, e0, mul_one] at h5
    rw [← h5]
    ring
  have e3 (x y : ZMod L) : (evenWave x - evenWave y)^2 + (oddWave x - oddWave y)^2 =
      2 * (1 - evenWave (y - x)) := by
    rw [wave_sub]
    linear_combination wave_sq x + wave_sq y
  have s1 : ∑ x : ZMod L × Plate M, (evenWave (x.1+1) - evenWave x.1)^2 +
      ∑ x : ZMod L × Plate M, (oddWave (x.1+1) - oddWave x.1)^2 = (L * (M:ℝ)^2) * (2 * (1 - q)) := by
    rw [← Finset.sum_add_distrib]
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have s2 : ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M,
        (evenWave (x.1+1) - evenWave x.1) * (evenWave (y.1+1) - evenWave y.1) *
          currentMean (N := N) i j β h L M (y - x) +
      ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M,
        (oddWave (x.1+1) - oddWave x.1) * (oddWave (y.1+1) - oddWave y.1) *
          currentMean (N := N) i j β h L M (y - x) =
      (L * (M:ℝ)^2) * (2 * (1 - q) * ∑ z : ZMod L × Plate M, evenWave z.1 *
        currentMean (N := N) i j β h L M z) := by
    rw [Finset.mul_sum, ← sum_differences (fun z => 2 * (1 - q) * (evenWave z.1 *
      currentMean (N := N) i j β h L M z)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_mul, e1, Prod.fst_sub]
    ring
  have s3 : ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M, h * h * (evenWave x.1 - evenWave y.1)^2 *
        torusKernel (N := N) i j β h (prismMap L M) (y - x) +
      ∑ x : ZMod L × Plate M, ∑ y : ZMod L × Plate M, h * h * (oddWave x.1 - oddWave y.1)^2 *
        torusKernel (N := N) i j β h (prismMap L M) (y - x) =
      (L * (M:ℝ)^2) * (2 * (h^2 * ∑ z : ZMod L × Plate M, (1 - evenWave z.1) *
        torusKernel (N := N) i j β h (prismMap L M) z)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_differences (fun z => 2 * (h^2 * ((1 - evenWave z.1) *
      torusKernel (N := N) i j β h (prismMap L M) z))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h5 := e3 x.1 y.1
    rw [← Prod.fst_sub] at h5
    linear_combination h^2 * torusKernel (N := N) i j β h (prismMap L M) (y - x) * h5
  have hT : (0:ℝ) < L * (M:ℝ)^2 := mul_pos (Nat.cast_pos.mpr (NeZero.pos L))
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) 2)
  refine mul_left_cancel₀ (show (2 * (L * (M:ℝ)^2)) ≠ 0 by positivity) ?_
  linear_combination hc + hs - 2 * β * contactMean (N := N) i j β h L M * s1 + 2 * β^2 * s2 + s3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
