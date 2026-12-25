module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Chain
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Grid
import Mathlib.Topology.Order.Compact

/-! The ordered comparison of two continuous weights on the unit cube, as the limit of
the comparison on finite grids, critical-state/work/moderate.md, section seven,
item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Filter MeasureTheory Finset
open scoped unitInterval Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mass of `F` times its relative entropy with respect to `w`. -/
def cubeEntropy (F w : (V → I) → ℝ) : ℝ :=
  (∫ x, F x * Real.log (F x / w x)) - (∫ x, F x) * Real.log ((∫ x, F x) / ∫ x, w x)

/-- The grid point of a table of cells which is indexed by an initial segment. -/
def gridPoint (V : Type*) [Fintype V] (n : ℕ) (x : Fin (Fintype.card V) → Fin (n+1)) (i : V) : I :=
  upper n (x (Fintype.equivFin V i))

theorem gridMean_point (n : ℕ) (f : (V → I) → ℝ) : gridMean n f =
    (((n : ℝ) + 1)⁻¹) ^ Fintype.card V * ∑ x, f (gridPoint V n x) := by
  rw [gridMean]
  refine congrArg (_ * ·) ?_
  exact (((Fintype.equivFin V).arrowCongr (Equiv.refl (Fin (n+1)))).symm.sum_comp
    fun x : V → Fin (n+1) => f fun i => upper n (x i)).symm

omit [DecidableEq V] in
theorem gridPoint_mono (n : ℕ) : Monotone (gridPoint V n) := fun _ _ h _ => monotone_upper n (h _)

omit [DecidableEq V] in
theorem gridPoint_inf (n : ℕ) (x y : Fin (Fintype.card V) → Fin (n+1)) :
    gridPoint V n (x ⊓ y) = gridPoint V n x ⊓ gridPoint V n y :=
  funext fun _ => (monotone_upper n).map_inf _ _

omit [DecidableEq V] in
theorem gridPoint_sup (n : ℕ) (x y : Fin (Fintype.card V) → Fin (n+1)) :
    gridPoint V n (x ⊔ y) = gridPoint V n x ⊔ gridPoint V n y :=
  funext fun _ => (monotone_upper n).map_sup _ _

theorem gridPoint_update (n : ℕ) (x : Fin (Fintype.card V) → Fin (n+1))
    (k : Fin (Fintype.card V)) (a : Fin (n+1)) : gridPoint V n (Function.update x k a) =
      Function.update (gridPoint V n x) ((Fintype.equivFin V).symm k) (upper n a) := by
  funext i
  by_cases h : i = (Fintype.equivFin V).symm k
  · subst h
    simp [gridPoint]
  · rw [Function.update_of_ne h, gridPoint, Function.update_of_ne]
    · rfl
    · exact fun hk => h (by rw [← hk, Equiv.symm_apply_apply])

omit [DecidableEq V] in
theorem count_point (n : ℕ) (K : ℝ) (x y : Fin (Fintype.card V) → Fin (n+1)) :
    count K x y =
      (univ.filter fun i : V => K * (gridPoint V n x i).val < (gridPoint V n y i).val).card := by
  have hn : (0:ℝ) < n + 1 := by positivity
  rw [← sum_boole, count, ← (Fintype.equivFin V).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  refine if_congr ?_ rfl rfl
  rw [gridPoint, gridPoint, upper_val, upper_val, mul_div_assoc', div_lt_div_iff_of_pos_right hn]

theorem grid_entropy (n : ℕ) (F w : (V → I) → ℝ) :
    (((n : ℝ) + 1)⁻¹) ^ Fintype.card V *
      entropy (fun x => F (gridPoint V n x)) (fun x => w (gridPoint V n x)) =
        gridMean n (fun x => F x * Real.log (F x / w x)) -
          gridMean n F * Real.log (gridMean n F / gridMean n w) := by
  have hc : (((n : ℝ) + 1)⁻¹) ^ Fintype.card V ≠ 0 := by positivity
  rw [gridMean_point, gridMean_point, gridMean_point, mul_div_mul_left _ _ hc, entropy]
  ring

omit [DecidableEq V] in
theorem integral_cube_pos {F : (V → I) → ℝ} (hc : Continuous F) (hF : ∀ x, 0 < F x) :
    0 < ∫ x, F x := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := V → I)) hc.continuousOn
  have h := integral_mono (integrable_const (F y))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (μ := volume)
    fun x => hy (Set.mem_univ x)
  rw [integral_const, probReal_univ, one_smul] at h
  exact (hF y).trans_le h

theorem compare_cube {R δ L : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (hL : 0 ≤ L)
    {w F G Φ Ψ : (V → I) → ℝ} (cw : Continuous w) (cF : Continuous F) (cG : Continuous G)
    (cΦ : Continuous Φ) (cΨ : Continuous Ψ) (hw : ∀ x, 0 < w x) (hF : ∀ x, 0 < F x)
    (hG : ∀ x, 0 < G x) (hFG : ∀ x y, F x * G y ≤ F (x ⊓ y) * G (x ⊔ y))
    (hR' : ∀ x i s, w (Function.update x i s) ≤ R * w x)
    (h : ∀ x y : V → I, x ≤ y → Ψ y ≤ Φ x +
      L * (univ.filter fun i => root R δ ^ 2 * (x i).val < (y i).val).card) :
    (∫ x, F x) * ∫ x, G x * Ψ x ≤ (∫ x, G x) * (∫ x, F x * Φ x) +
      L * δ * ((∫ x, G x) * cubeEntropy F w + (∫ x, F x) * cubeEntropy G w) := by
  have key (n : ℕ) : gridMean n F * gridMean n (fun x => G x * Ψ x) ≤
      gridMean n G * gridMean n (fun x => F x * Φ x) + L * δ *
        (gridMean n G * (gridMean n (fun x => F x * Real.log (F x / w x)) -
          gridMean n F * Real.log (gridMean n F / gridMean n w)) +
        gridMean n F * (gridMean n (fun x => G x * Real.log (G x / w x)) -
          gridMean n G * Real.log (gridMean n G / gridMean n w))) := by
    have hf : Flat R fun x => w (gridPoint V n x) := fun x k a => by
      dsimp only
      rw [gridPoint_update]
      exact hR' _ _ _
    have hs := compare_chain (M := n+1) hδ hR hL (Fintype.card V)
      (f := fun x => F (gridPoint V n x)) (g := fun x => G (gridPoint V n x))
      (m := fun x => w (gridPoint V n x)) (k := fun x => w (gridPoint V n x))
      (Φ := fun x => Φ (gridPoint V n x)) (Ψ := fun x => Ψ (gridPoint V n x))
      (fun _ => hF _) (fun _ => hG _) (fun _ => hw _) (fun _ => hw _)
      (fun x y => by rw [gridPoint_inf, gridPoint_sup]; exact hFG _ _) hf hf fun x y hxy => by
        rw [count_point]
        exact h _ _ (gridPoint_mono n hxy)
    have hc : 0 ≤ (((n : ℝ) + 1)⁻¹) ^ Fintype.card V := by positivity
    have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hc hc)
    rw [← grid_entropy, ← grid_entropy]
    simp only [gridMean_point]
    linarith
  have lw := tendsto_gridMean cw
  have lF := tendsto_gridMean cF
  have lG := tendsto_gridMean cG
  have pw := integral_cube_pos cw hw
  have pF := integral_cube_pos cF hF
  have pG := integral_cube_pos cG hG
  have eF := tendsto_gridMean (cF.mul ((cF.div cw fun x => (hw x).ne').log
    fun x => (div_pos (hF x) (hw x)).ne'))
  have eG := tendsto_gridMean (cG.mul ((cG.div cw fun x => (hw x).ne').log
    fun x => (div_pos (hG x) (hw x)).ne'))
  exact le_of_tendsto_of_tendsto' (lF.mul (tendsto_gridMean (cG.mul cΨ)))
    ((lG.mul (tendsto_gridMean (cF.mul cΦ))).add
      (((lG.mul (eF.sub (lF.mul ((lF.div lw pw.ne').log (div_pos pF pw).ne')))).add
        (lF.mul (eG.sub (lG.mul ((lG.div lw pw.ne').log (div_pos pG pw).ne'))))).const_mul (L * δ)))
    key

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
