module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Local
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sum over the sites of the balances with a nonnegative cutoff. Every bond is
counted once, so the antisymmetric part of the rates appears,
continuity/scalar-variance/shell.md (16). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Walk (Walks pot push speed rate inflow inner)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Q S T : Finset Site} {g φ : Site → ℝ}

/-- The ordered pairs of neighbours and the bonds. -/
theorem sum_neighbours (hT : ∀ x ∈ S, x ∈ T ∧ ∀ k : Fin 3, x - Pi.single k 1 ∈ T)
    {f : Site → Site → ℝ} (hf : ∀ x ∉ S, ∀ y, f x y = 0) :
    ∑ x ∈ S, ∑ y ∈ adjacent x, f x y =
      ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), (f e.1 (target e) + f (target e) e.1) := by
  have h1 (k : Fin 3) : ∑ x ∈ S, f x (x + Pi.single k 1) = ∑ x ∈ T, f x (x + Pi.single k 1) :=
    Finset.sum_subset (fun x hx => (hT x hx).1) fun x _ hx => hf x hx _
  have h2 (k : Fin 3) : ∑ x ∈ S, f x (x - Pi.single k 1) = ∑ x ∈ T, f (x + Pi.single k 1) x := by
    have h3 := Finset.sum_map S (Equiv.subRight (Pi.single k (1:ℤ) : Site)).toEmbedding
      fun x => f (x + Pi.single k 1) x
    simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel] at h3
    rw [← h3]
    refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => hf _ (fun h => hx ?_) _
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact (hT z hz).2 k
    · exact Finset.mem_map.mpr ⟨_, h, add_sub_cancel_right x _⟩
  have h3 : ∑ x ∈ S, ∑ y ∈ adjacent x, f x y = ∑ k : Fin 3, ∑ x ∈ S,
      (f x (x + Pi.single k 1) + f x (x - Pi.single k 1)) := by
    simp only [sum_adjacent]
    exact Finset.sum_comm
  rw [h3, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  rfl

theorem inflow_eq (β : ℝ) (E : Axes N) (x : Site) (σ : SpinConfiguration N) :
    inflow β E x σ = ∑ y ∈ adjacent x, rate β E y x σ := by
  rw [inflow, Walk.pressure, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [rate, ite_eq_left (Directional.adjacent_symm hy)]
  ring

/-- The change of the cutoff times the difference of the weighted squares. -/
def stir (β R : ℝ) (E : Axes N) (Q : Finset Site) (g φ : Site → ℝ) (e : LatticeBond)
    (σ : SpinConfiguration N) : ℝ :=
  (φ (target e) - φ e.1) * (rate β E (target e) e.1 σ * pot β R E Q g e.1 σ ^ 2 -
    rate β E e.1 (target e) σ * pot β R E Q g (target e) σ ^ 2)

/-- The energy of a bond with the values of the cutoff at the ends. -/
def kept (β R : ℝ) (E : Axes N) (Q : Finset Site) (g φ : Site → ℝ) (e : LatticeBond)
    (σ : SpinConfiguration N) : ℝ :=
  (φ e.1 * rate β E e.1 (target e) σ + φ (target e) * rate β E (target e) e.1 σ) *
    (pot β R E Q g (target e) σ - pot β R E Q g e.1 σ) ^ 2

/-- The balances with the cutoff in one environment. -/
theorem sum_balance (hT : ∀ x ∈ S, x ∈ T ∧ ∀ k : Fin 3, x - Pi.single k 1 ∈ T)
    (hφ : ∀ x ∉ S, φ x = 0) (σ : SpinConfiguration N) :
    ∑ x ∈ S, φ x * (inflow β E x σ * pot β R E Q g x σ ^ 2 + spent β R E Q g x σ -
        paid β R E Q g x σ) =
      ∑ e ∈ T ×ˢ (Finset.univ : Finset (Fin 3)), (kept β R E Q g φ e σ - stir β R E Q g φ e σ) -
        2 * ∑ x ∈ S, φ x * (speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ) := by
  let u (x : Site) := pot β R E Q g x σ
  let f (x y : Site) : ℝ := φ x * (rate β E y x σ * u x ^ 2 + rate β E x y σ * (u x - u y) ^ 2 -
    rate β E x y σ * u y ^ 2)
  have h1 (x : Site) : φ x * (inflow β E x σ * pot β R E Q g x σ ^ 2 + spent β R E Q g x σ -
      paid β R E Q g x σ) = ∑ y ∈ adjacent x, f x y -
        2 * (φ x * (speed β E x σ * push β R E Q g x σ * pot β R E Q g x σ)) := by
    rw [inflow_eq, spent, paid, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_neighbours hT fun x hx y => by simp only [f, hφ x hx, zero_mul]]
  refine congrArg (· - _) (Finset.sum_congr rfl fun e _ => ?_)
  simp only [f, u, kept, stir]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
