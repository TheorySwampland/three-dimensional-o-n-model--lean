module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Simplex
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Unique

/-! The times of all bridges at a common site, reconnect/pin.md (3), (4). On the event that
every bridge visits the site they are Dirichlet distributed with one unit parameter for
every bridge and the parameter `N / 2` for the remaining squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal
open Product (table)
open QuantumFieldTheory.SpinField.NonGaussian

theorem gamma_shift {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∏ s ∈ Finset.range n, (b + s)) * Real.Gamma b = Real.Gamma (b + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, mul_comm,
      ← Real.Gamma_add_one (by positivity)]
    congr 1
    push_cast
    ring

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {k : ℕ} {f h : Fin k → I → ℝ}

/-- The table with all labels `f`, `h` positive and all negative labels at `o`. -/
def pinned (u v : E → I) (J : E → ℝ) (i j : Fin N) (f h : Fin k → I → ℝ) (o : I) :
    ℝ :=
  table u v J i j (ends f + ends h) (Multiset.replicate (2 * k) (Pi.single o 1)) /
    (2 * k).factorial

theorem pinned_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l)
    (o : I) : 0 ≤ pinned u v J i j f h o := by
  have hx : (0 : I → ℝ) ≤ Pi.single o 1 := Pi.single_nonneg.mpr zero_le_one
  exact div_nonneg (Product.table_nonneg hij hJ (fun p hp => (Multiset.mem_add.mp hp).elim
    (ends_nonneg hf p) (ends_nonneg hh p)) fun p hp => (Multiset.eq_of_mem_replicate hp).symm ▸ hx)
    (Nat.cast_nonneg _)

/-- The factor of the Dirichlet weight. -/
def strength (u v : E → I) (J : E → ℝ) (i j : Fin N) (f h : Fin k → I → ℝ) (o : I) : ℝ :=
  pinned u v J i j f h o * Real.Gamma (half N + (2 * k : ℕ)) / Real.Gamma (half N)

theorem strength_nonneg (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l)
    (o : I) : 0 ≤ strength u v J i j f h o :=
  div_nonneg (mul_nonneg (pinned_nonneg hij hJ hf hh o) (Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg (half_pos N) (Nat.cast_nonneg _))).le)
    (Real.Gamma_pos_of_pos (half_pos N)).le

/-- The mixed moments of the times at `o` in closed form. -/
theorem time_moment (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l)
    (o : I) (p : Fin k → ℕ) :
    ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) ∂bridges (graph u v J hJ) i j f h =
      ENNReal.ofReal (strength u v J i j f h o * ((∏ l, ((p l + 1).factorial : ℝ)) *
        Real.Gamma (half N) / Real.Gamma (half N + (2 * k + ∑ l, p l : ℕ)))) := by
  have hκ := half_pos N
  have hb : 0 < half N + (2 * k : ℕ) := add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg _)
  let n := ∑ l, p l
  let P : ℝ := ∏ s ∈ Finset.range n, (half N + (2 * k : ℕ) + s)
  have hP : 0 < P := Finset.prod_pos fun s _ => add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)
  have hm := bridges_powers (i := i) (j := j) (graph u v J hJ) o hij k f h p
  rw [through_table o hij hJ k hf hh, ← ENNReal.ofReal_prod_of_nonneg fun s _ =>
    (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)).le] at hm
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hP).ne' ENNReal.ofReal_ne_top).mp
    (hm.trans ?_)
  have hF : (∏ l, ((p l + 1).factorial : ℝ≥0∞)) =
      ENNReal.ofReal (∏ l, ((p l + 1).factorial : ℝ)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => Nat.cast_nonneg _]
    exact Finset.prod_congr rfl fun _ _ => (ENNReal.ofReal_natCast _).symm
  rw [hF, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hP.le]
  refine congrArg ENNReal.ofReal ?_
  have hg : P * Real.Gamma (half N + (2 * k : ℕ)) = Real.Gamma (half N + (2 * k + n : ℕ)) := by
    rw [gamma_shift hb n]
    congr 1
    push_cast
    ring
  have h₁ := (Real.Gamma_pos_of_pos hκ).ne'
  have h₂ := (Real.Gamma_pos_of_pos hb).ne'
  change _ * pinned u v J i j f h o = P * (strength u v J i j f h o * (_ * _ /
    Real.Gamma (half N + (2 * k + n : ℕ))))
  rw [← hg, strength]
  field_simp

/-- The times at `o` of all bridges. -/
def reads (o : I) (T : Fin k → I → ℝ) : Fin k → ℝ := fun l => T l o

omit [Fintype I] [DecidableEq I] in
theorem measurable_reads (o : I) : Measurable (reads (k := k) o) :=
  measurable_pi_iff.mpr fun l => (measurable_pi_apply o).comp (measurable_pi_apply l)

/-- The product of all times. -/
def product (t : Fin k → ℝ) : ℝ≥0∞ := ∏ l, ENNReal.ofReal (t l)

theorem measurable_product : Measurable (product (k := k)) :=
  Finset.measurable_fun_prod _ fun l _ => (measurable_pi_apply l).ennreal_ofReal

/-- The Dirichlet weight on the open simplex. -/
def rest (N : ℕ+) (t : Fin k → ℝ) : ℝ≥0∞ :=
  (simplex k 1).indicator (fun t => ENNReal.ofReal ((1 - ∑ l, t l) ^ (half N - 1))) t

theorem measurable_rest (N : ℕ+) : Measurable (rest (k := k) N) :=
  (((measurable_const.sub (Finset.measurable_fun_sum _ fun l _ =>
    measurable_pi_apply l)).pow_const _).ennreal_ofReal).indicator (measurableSet_simplex k 1)

theorem rest_integral (N : ℕ+) {a : Fin k → ℝ} (ha : ∀ l, 0 < a l) :
    ∫⁻ t, (∏ l, ENNReal.ofReal (t l) ^ (a l - 1)) * rest N t =
      ENNReal.ofReal ((∏ l, Real.Gamma (a l)) * Real.Gamma (half N) /
        Real.Gamma (half N + ∑ l, a l)) := by
  have hs := simplex_integral k ha (half_pos N) one_pos
  rw [Real.one_rpow, one_mul] at hs
  rw [← hs]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ simplex k 1
  · rw [rest, indicator_of_mem ht, indicator_of_mem ht, weigh, ENNReal.ofReal_mul
      (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (ht.1 l).le _),
      ENNReal.ofReal_prod_of_nonneg fun l _ => Real.rpow_nonneg (ht.1 l).le _]
    refine congrArg (· * _) (Finset.prod_congr rfl fun l _ => ?_)
    exact ENNReal.ofReal_rpow_of_pos (ht.1 l)
  · rw [rest, indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
