module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Result

/-! A single family of inequalities for arbitrary outer records.
The full projections and the records sampled by the coins are
instances of the same pendant comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

structure Model (hab : a ≠ b) (H : Space N T → ℝ) (h : ℝ) : Prop where
  cont : Continuous H
  basic : ∀ S σ, Marked.Basic (fun i => mag hab H S i σ)
    (fun i => harmonic hab H S i σ) (fun i j => plane hab H S i j σ)
    (fun i j => triple hab H S i j σ) (Spectral.transverse hab H S σ) (fun _ => h)

theorem model [AddCommGroup T] (hab : a ≠ b) (π : Site →+ T) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hh : 0 ≤ h) : Model hab (pendantAction β π a b s h) h := by
  refine ⟨Compare.continuous_pendant _ _ _ _ _ _, ?_⟩
  intro S σ
  rw [Compare.pendantAction_eq]
  have hx := Marked.look_basic (Compare.easy_pendant hab hβ hs hh) source (sink π) S σ
  simpa only [mag, harmonic, plane, triple, Spectral.transverse, Column.mag, Column.same,
    Sign.triple, Column.pair, Column.read, sq, Matrix.of_apply] using hx.pendant

variable {hab : a ≠ b}
namespace Model

variable (g : Model hab H h)
include g

theorem data_basic (t L : ℝ) (ω : T → Bool) (σ : Space N T) :
    Upper.Basic (data hab H t L ω σ) h := g.basic _ _

theorem mag_nonneg (i : T) (S : Finset (Vertex T)) (σ : Space N T) :
    0 ≤ mag hab H S i σ := (g.basic S σ).x_nonneg i

theorem harmonic_nonneg (i : T) (S : Finset (Vertex T)) (σ : Space N T) :
    0 ≤ harmonic hab H S i σ := (g.basic S σ).A_nonneg i

theorem plane_nonneg (i j : T) (S : Finset (Vertex T)) (σ : Space N T) :
    0 ≤ plane hab H S i j σ := (g.basic S σ).B_nonneg i j

theorem triple_nonneg (i j : T) (S : Finset (Vertex T)) (σ : Space N T) :
    0 ≤ triple hab H S i j σ := (g.basic S σ).H_nonneg i j

theorem kernel_nonneg (i j : T) (S : Finset (Vertex T)) (σ : Space N T) :
    0 ≤ kernel hab H S i j σ := (g.basic S σ).K_nonneg i j

theorem sum_kernel (i : T) (S : Finset (Vertex T)) (σ : Space N T) :
    (∑ j, h * kernel hab H S i j σ) = mag hab H S i σ := (g.basic S σ).K_sum i

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
