module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Region
public import Mathlib.Order.Filter.Curry

/-! The order of limits in the fat mark estimate. First refine the mesh, then thin the
tubes at fixed relative distance from their ends, then remove the ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

/-- Margin exponent, first tube exponent and mesh exponent. -/
abbrev Run := ℕ × ℕ × ℕ

def refineLimit : Filter Run := atTop.curry (atTop.curry atTop)

theorem eventually_refine {p : Run → Prop} : (∀ᶠ t in refineLimit, p t) ↔
    ∀ᶠ h in atTop, ∀ᶠ a in atTop, ∀ᶠ g in atTop, p (h, a, g) := Iff.rfl

instance : NeBot refineLimit := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _t in refineLimit, False := by rw [h]; simp
  obtain ⟨_, hh⟩ := (eventually_refine.mp he).exists
  obtain ⟨_, ha⟩ := hh.exists
  obtain ⟨_, hfalse⟩ := ha.exists
  exact hfalse

abbrev Run.h (t : Run) := t.1
abbrev Run.a (t : Run) := t.2.1
abbrev Run.g (t : Run) := t.2.2

/-- The exponents of the tubes in a family of size `k`. -/
def Run.level (t : Run) (k : ℕ) (i : Fin k) := 3 ^ i.val * t.a

def Run.last (t : Run) (k : ℕ) := 3 ^ k * t.a

def Run.cells (t : Run) (k g₀ : ℕ) (U : Finset Cell) := deep_cells t.h g₀ t.g (t.level k) U

variable {k g₀ D b : ℕ} {t : Run} {U : Finset Cell} {x : Cell}

theorem Run.interval (t : Run) {k : ℕ} (i : Fin k) : t.a ≤ t.level k i ∧ t.level k i ≤ t.last k := by
  exact ⟨Nat.le_mul_of_pos_left _ (by positivity : 0 < 3 ^ i.val),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) i.isLt.le)⟩

theorem Run.le_last (t : Run) (k : ℕ) : t.a ≤ t.last k :=
  Nat.le_mul_of_pos_left _ (by positivity : 0 < 3 ^ k)

theorem Run.cells_sub (t : Run) (k g₀ : ℕ) (U : Finset Cell) :
    t.cells k g₀ U ⊆ refine_cells g₀ t.g U := fun _ hx => (mem_deep_cells.mp hx).1

theorem tendsto_margin : Tendsto Run.h refineLimit atTop := by
  exact fun _ hp => eventually_refine.mpr (Filter.Eventually.mono hp fun _ ht => .of_forall fun _ => .of_forall fun _ => ht)

theorem tendsto_first : Tendsto Run.a refineLimit atTop := by
  exact fun _ hp => eventually_refine.mpr (.of_forall fun _ => Filter.Eventually.mono hp fun _ ht => .of_forall fun _ => ht)

theorem tendsto_mesh : Tendsto Run.g refineLimit atTop :=
  fun _ hp => eventually_refine.mpr (.of_forall fun _ => .of_forall fun _ => hp)

theorem tendsto_level (i : Fin k) : Tendsto (fun t : Run => t.level k i) refineLimit atTop :=
  tendsto_atTop_mono (fun t => (t.interval i).1) tendsto_first

theorem spaced (k : ℕ) : ∀ᶠ t in refineLimit, Spaced t.h (t.level k) := by
  refine eventually_refine.mpr (.of_forall fun h => ?_)
  filter_upwards [eventually_ge_atTop (h + 3)] with a ha
  refine .of_forall fun g i j hij => ?_
  have h1 : 3 * Run.level (h, a, g) k i ≤ Run.level (h, a, g) k j := by
    rw [Run.level, Run.level, ← mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)
  have h2 : h + 3 ≤ Run.level (h, a, g) k i := ha.trans (Run.interval (h, a, g) i).1
  change 2 * Run.level (h, a, g) k i + h + 3 ≤ Run.level (h, a, g) k j
  omega

theorem fine (k : ℕ) : ∀ᶠ t in refineLimit, 2 * t.last k + t.h ≤ t.g :=
  eventually_refine.mpr (.of_forall fun h => .of_forall fun a => eventually_ge_atTop (2 * (3 ^ k * a) + h))

theorem Run.deep (hf : 2 * t.last k + t.h ≤ t.g) (hx : x ∈ t.cells k g₀ U) :
    ∀ y ∈ room t.g x, Deep t.h t.g (t.level k) x y := fun _ hy =>
  deep_of_away le_rfl (fun i => by have := (t.interval i).2; omega)
    (mem_deep_cells.mp hx).2 self_mem_parts hy

theorem tendsto_side : Tendsto side atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem tendsto_loss (k : ℕ) :
    Tendsto (fun t : Run => loss t.a (t.last k)) refineLimit (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h1 := tendsto_side.add (((hi.const_mul (2 * (3 : ℝ) ^ k - 1)).add (hi.pow 2)).const_mul 2)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h1
  refine (h1.comp tendsto_first).congr' ?_
  filter_upwards [tendsto_first.eventually (eventually_gt_atTop 0)] with t ht
  have h2 : (0 : ℝ) < t.a := by exact_mod_cast ht
  simp only [Function.comp_apply, side, loss, Run.last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- The volume of a finite region written in cells. -/
def size (g : ℕ) (U : Finset Cell) : ℝ := U.card * side g ^ 3

theorem size_nonneg (g : ℕ) (U : Finset Cell) : 0 ≤ size g U :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (side_pos _).le _)

theorem size_mono {U' : Finset Cell} (h : U ⊆ U') (g : ℕ) : size g U ≤ size g U' :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) (pow_nonneg (side_pos _).le _)

theorem size_refine (hg : g₀ ≤ t.g) (U : Finset Cell) :
    size t.g (refine_cells g₀ t.g U) = size g₀ U := card_refine hg

theorem size_cells (hg : g₀ ≤ t.g) (k : ℕ) (U : Finset Cell) :
    size t.g (t.cells k g₀ U) ≤ size g₀ U :=
  (size_mono (t.cells_sub _ _ _) _).trans_eq (size_refine hg U)

theorem tendsto_shallow (k g₀ : ℕ) (U : Finset Cell) : Tendsto (fun t : Run =>
    size t.g (refine_cells g₀ t.g U \ t.cells k g₀ U)) refineLimit (𝓝 0) := by
  have h1 := ((tendsto_side.comp tendsto_margin).const_mul (2 * (k : ℝ))).mul_const (size g₀ U)
  rw [mul_zero, zero_mul] at h1
  refine squeeze_zero' (.of_forall fun _ => size_nonneg _ _) ?_ h1
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀), fine k] with t h0 hg
  have h2 : g₀ ≤ t.g := h0.trans ((t.le_last k).trans (by omega))
  have h3 := card_shallow (U := U) (q := t.level k) (h := t.h) (g₀ := g₀) (g₁ := t.g)
    fun i => ⟨h0.trans (t.interval i).1, by have := (t.interval i).2; omega⟩
  rw [Fintype.card_fin] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (side_pos t.g).le 3)
  rw [mul_assoc, card_refine h2] at h4
  exact h4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
