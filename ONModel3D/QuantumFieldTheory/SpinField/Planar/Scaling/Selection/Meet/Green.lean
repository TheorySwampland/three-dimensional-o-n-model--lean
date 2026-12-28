module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Trichotomy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Cylinder
import Mathlib.Tactic.Positivity

/-! Uniform tests of bounded observations on logarithmic windows
and the sharp two-variable error on each fixed cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

open scoped Classical

variable {ι J I E F G H R X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι} {a : ι → ℝ}
    {d : ℕ → J → ι → ℝ} {r : ℕ → I → ι → ℝ}

/-- Seminorm estimates at each fixed degree, with no uniform
bound in the degree required. The two tested equations can use
different spaces from the linear inverse. -/
def System (H R X E F G : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (l : Filter ι) (a : ι → ℝ)
    (d : ℕ → J → ι → ℝ) (r : ℕ → I → ι → ℝ) : Prop :=
  ∀ᶠ m in atTop, (∀ j, Estimates H R X l a m (d m j) (r m)) ∧
    ∀ i, ∃ j, Nonempty (Equation E F G l a m (d m j) (r m i))

theorem System.interior (h : System H R X E F G l a d r) (ha : PositiveScale l a) :
    ∀ᶠ m in atTop, Interior l a m (d m) (r m) := by
  filter_upwards [h,eventually_ge_atTop 1] with m hs hm
  exact Green.interior ha hm hs.1 hs.2

/-- Uniformly in the current layer, support radius and choice of a
bounded test. The spatial exponent can be fixed after choosing m.
There is no count of the possible report values. -/
theorem System.box {Ω : ι → Type*} {B : ∀ s, Ω s → ℝ} {n : ∀ s, Ω s → ℕ}
    {u : ∀ s, Ω s → ℝ} {v : ℕ → ∀ s, Ω s → ℝ}
    (h : System H R X E F G l a d r) (ha : PositiveScale l a)
    (hB : ∀ᶠ s in l, ∀ x, 0 ≤ B s x)
    (ht : ∀ᶠ m in atTop, ∃ j, ∃ b : ℕ, ∀ᶠ s in l, ∀ x,
      |u s x - v m s x| ≤ ‖d m j s‖ * ((1+(n s x:ℝ))^b * B s x)) (N : ℕ) :
    ∀ᶠ m in atTop, ∃ b : ℕ, ∀ᶠ s in l, ∀ x,
      |u s x - v m s x| ≤ a s ^ N * ((1+(n s x:ℝ))^b * B s x) := by
  filter_upwards [h.interior ha, ht, eventually_ge_atTop (N+1)] with m hi hm hn
  obtain ⟨j,b,h₀⟩ := hm
  obtain ⟨C,hC,h₁⟩ := (hi.bound ha j).exists_pos
  have he := ha.zero.const_mul C
  rw [mul_zero] at he
  refine ⟨b,?_⟩
  filter_upwards [hB,h₀,h₁.bound,he.eventually_le_const zero_lt_one,ha.pos,
    ha.zero.eventually_le_const zero_lt_one] with s hs hu hv hc hp hl
  intro x
  refine (hu x).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hs x)))
  rw [Real.norm_of_nonneg (pow_nonneg hp.le _)] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hl hn) hC.le).trans ?_)
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hp.le _) hc

/-- A fixed cylinder also has the sharp two-variable remainder at
any prescribed lower order, using bounded coefficients on that cylinder. -/
theorem System.cylinder {A : Type*} {t : ι → Reference.Table A}
    {y : ι → E} {w : ι → ℝ} {u : Reference.Expansion ι A E} {S : Finset Site}
    {M N : ℕ} (h : System H R X E F G l (scale y w M) d r)
    (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : N ≤ M) (hN : 0 < N)
    (ht : Tests l y t u d S) (x : ↥S → A) (hb : BoundedCoeff l (u S x)) (k : ℕ) :
    (fun s => jet (u S x) k y s - t s S x) =O[l] error y w k N := by
  have ha := hs.positive hw (hN.trans_le hM)
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop k).and
    (ht.accurate ha (h.interior ha) x (k+1))).exists
  exact hb.lower hs hM (Nat.lt_succ_self _) hm he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
