module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Volume
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Measurable
import ONModel3D.StatisticalMechanics.Stiffness.Local.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The free two-point function in infinite volume. It is the limit along all
finite regions, it is supermultiplicative by the second Griffiths inequality,
and at neighbours it is bounded below by a single bond, continuity/stem.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical Topology

section Pair

variable {V : Type} [Fintype V] {K : V → V → ℝ}

private theorem correlation_bool (J : Bool → Bool → ℝ) {t : ℝ} (h : J false true = t)
    (h₀ : J true false = 0) (h₁ : ∀ b, J b b = 0) : correlation J 0 false true = Real.tanh t := by
  have he (i : Fintype (Bool → Bool)) (F : (Bool → Bool) → ℝ) :
      @Finset.sum _ _ _ (@Finset.univ _ i) F =
        ∑ p : Bool × Bool, F ((Equiv.boolArrowEquivProd Bool).symm p) := by
    convert ((Equiv.boolArrowEquivProd Bool).symm.sum_comp F).symm
  have hs (a b c : Bool) : (Equiv.boolArrowEquivProd Bool).symm (a, b) c = if c then b else a := by
    cases c <;> rfl
  have hc : 0 < Real.exp t + Real.exp (-t) := by positivity
  simp only [correlation, average, part, mass, hamiltonian, he, Fintype.sum_prod_type,
    Fintype.sum_bool, hs, h, h₀, h₁, sgn, Pi.zero_apply]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, neg_neg, neg_zero,
    add_zero, zero_add]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

/-- One coupling bounds the two-point function without field from below. -/
theorem tanh_le_correlation (hK : ∀ i j, 0 ≤ K i j) {i j : V} (hij : i ≠ j) :
    Real.tanh (K i j) ≤ correlation K 0 i j := by
  let ι (b : Bool) : V := if b then j else i
  have hι : Function.Injective ι := by
    intro b c h
    cases b <;> cases c <;> first | rfl | exact (hij h).elim | exact (hij h.symm).elim
  let L (u v : V) : ℝ := if u = i ∧ v = j then K i j else 0
  let J (b c : Bool) : ℝ := if b = false ∧ c = true then K i j else 0
  have h0 : correlation L 0 i j = correlation J 0 false true := by
    refine correlation_comp hι (J := J) (K := L) (i := false) (j := true) (fun b c => ?_)
      (fun w hw z => ite_eq_right fun h => hw ⟨false, h.1.symm⟩)
      fun z hz w => ite_eq_right fun h => hz ⟨true, h.2.symm⟩
    cases b <;> cases c <;> simp [L, J, ι, hij, hij.symm]
  rw [← correlation_bool J (t := K i j) (by simp [J]) (by simp [J]) (by simp [J]), ← h0]
  refine IsingI.Barrier.correlation_mono_coupling (fun u v => ?_) (fun u v => ?_) i j
  · unfold L
    split
    · exact hK i j
    · exact le_rfl
  · change (if u = i ∧ v = j then K i j else 0) ≤ K u v
    split
    next h => rw [h.1, h.2]
    next => exact hK u v

/-- The two-point function without field is supermultiplicative. -/
theorem correlation_mul_le (hK : ∀ i j, 0 ≤ K i j) (i j k : V) :
    correlation K 0 i j * correlation K 0 j k ≤ correlation K 0 i k := by
  have h := Local.cov_two_two_nonneg hK (h := 0) (fun _ => le_rfl) i j j k
  have he : (fun σ : V → Bool => sgn (σ i) * sgn (σ j) * (sgn (σ j) * sgn (σ k))) =
      fun σ => sgn (σ i) * sgn (σ k) := by
    funext σ
    linear_combination (sgn (σ i) * sgn (σ k)) * sgn_sq (σ j)
  rw [Local.cov, he, sub_nonneg] at h
  exact h

omit K in
theorem continuous_correlation {X : Type*} [TopologicalSpace X] {K : X → V → V → ℝ}
    (hK : ∀ i j, Continuous fun x => K x i j) (i j : V) :
    Continuous fun x => correlation (K x) 0 i j := by
  have hc (σ : V → Bool) : Continuous fun x => mass (K x) 0 σ :=
    ((continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      ((hK u v).mul continuous_const).mul continuous_const).add continuous_const).rexp
  exact (continuous_finsetSum _ fun σ _ => (hc σ).mul continuous_const).div
    (continuous_finsetSum _ fun σ _ => hc σ) fun x => (part_pos _ _).ne'

end Pair

variable {β : ℝ} {Λ Ω : Finset Site} {a : Site → ℝ} {x y z : Site}

theorem bddAbove_free (β : ℝ) (a : Site → ℝ) (x y : Site) :
    BddAbove (Set.range fun Λ => freeBox β Λ a x y) :=
  ⟨1, by rintro _ ⟨Λ, rfl⟩; exact freeBox_le_one β Λ a x y⟩

theorem freeBox_le_free (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    freeBox β Λ a x y ≤ free β a x y := le_ciSup (bddAbove_free β a x y) Λ

theorem free_le_one (β : ℝ) (a : Site → ℝ) (x y : Site) : free β a x y ≤ 1 :=
  ciSup_le fun Λ => freeBox_le_one β Λ a x y

theorem free_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) : 0 ≤ free β a x y :=
  (freeBox_nonneg hβ ha ∅ x y).trans (freeBox_le_free β ∅ a x y)

theorem tendsto_free (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    Tendsto (fun Λ => freeBox β Λ a x y) atTop (𝓝 (free β a x y)) :=
  tendsto_atTop_ciSup (fun _ _ h => freeBox_mono hβ ha h x y) (bddAbove_free β a x y)

theorem pairs_bond_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site) (i j : ↥Λ) :
    0 ≤ Local.pairs Λ (Frozen.bond β a) i j := Local.pairs_nonneg (Frozen.bond_nonneg hβ ha) i j

/-- The second Griffiths inequality in infinite volume. -/
theorem free_mul_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y z : Site) :
    free β a x y * free β a y z ≤ free β a x z := by
  refine le_of_tendsto ((tendsto_free hβ ha x y).mul (tendsto_free hβ ha y z)) ?_
  filter_upwards [eventually_ge_atTop {x, y, z}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  have hz : z ∈ Λ := hΛ (by simp)
  refine le_trans ?_ (freeBox_le_free β Λ a x z)
  rw [freeBox_in β a hx hy, freeBox_in β a hy hz, freeBox_in β a hx hz]
  exact correlation_mul_le (pairs_bond_nonneg hβ ha Λ) _ _ _

theorem freeBox_comm (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    freeBox β Λ a x y = freeBox β Λ a y x := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [freeBox_in β a h.1 h.2, freeBox_in β a h.2 h.1]
    exact congrArg _ (funext fun σ => mul_comm _ _)
  · rw [freeBox_out β a h, freeBox_out β a fun h' => h h'.symm]

theorem free_comm (β : ℝ) (a : Site → ℝ) (x y : Site) : free β a x y = free β a y x :=
  iSup_congr fun Λ => freeBox_comm β Λ a x y

theorem free_self (β : ℝ) (a : Site → ℝ) (x : Site) : free β a x x = 1 := by
  refine le_antisymm (free_le_one β a x x) ?_
  refine le_trans (le_of_eq ?_) (freeBox_le_free β {x} a x x)
  rw [freeBox_in β a (Finset.mem_singleton_self x) (Finset.mem_singleton_self x), correlation]
  simp only [sgn_sq, average_const]

/-- A single bond bounds the free two-point function at neighbours. -/
theorem tanh_le_free (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x : Site) (k : Fin 3) :
    Real.tanh (β * (a x * a (x + Pi.single k 1))) ≤ free β a x (x + Pi.single k 1) := by
  let y := x + Pi.single k 1
  have hs (l : Fin 3) : x + Pi.single l 1 = y ↔ l = k := by
    constructor
    · intro h
      have h' := congrFun (add_left_cancel h) l
      by_contra hn
      simp [hn] at h'
    · rintro rfl
      rfl
  have hne : x ≠ y := by
    intro h
    have := congrFun h k
    simp [y] at this
  have hx : x ∈ ({x, y} : Finset Site) := by simp
  have hy : y ∈ ({x, y} : Finset Site) := by simp
  refine le_trans ?_ (freeBox_le_free β {x, y} a x y)
  rw [freeBox_in β a hx hy]
  have h := tanh_le_correlation (pairs_bond_nonneg hβ ha {x, y}) (i := ⟨x, hx⟩) (j := ⟨y, hy⟩)
    fun h => hne (congrArg (Subtype.val : ↥({x, y} : Finset Site) → Site) h)
  rw [pairs_apply] at h
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

theorem free_shift (β : ℝ) (a : Site → ℝ) (z x y : Site) :
    free β (fun w => a (z + w)) x y = free β a (z + x) (z + y) := by
  refine le_antisymm (ciSup_le fun Λ => ?_) (ciSup_le fun Λ => ?_)
  · rw [← freeBox_move]
    exact freeBox_le_free β _ a _ _
  · have h := freeBox_move β (move (-z) Λ) a z x y
    have hm : move z (move (-z) Λ) = Λ := by
      ext w
      rw [show w = z + (-z + w) by abel, mem_move, mem_move, show z + (-z + w) = w by abel]
    rw [hm] at h
    rw [h]
    exact freeBox_le_free β _ _ x y

theorem continuous_freeBox (β : ℝ) (Λ : Finset Site) (x y : Site) :
    Continuous fun a : Site → ℝ => freeBox β Λ a x y := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · simp only [freeBox_in β _ h.1 h.2]
    refine continuous_correlation (fun u v => ?_) _ _
    simp only [pairs_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    split
    · exact continuous_const.mul ((continuous_apply _).mul (continuous_apply _))
    · exact continuous_const
  · simp only [freeBox_out β _ h]
    exact continuous_const

theorem measurable_free (β : ℝ) (x y : Site) : Measurable fun a : Site → ℝ => free β a x y :=
  .iSup fun Λ => (continuous_freeBox β Λ x y).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
