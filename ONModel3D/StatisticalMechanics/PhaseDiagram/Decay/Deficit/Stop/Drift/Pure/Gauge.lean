module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Result

/-! One fixed price on every pair of marked rectangles. Inserting a low factor
on the opposite side acts on the transpose with the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value scalar Natural turn piece)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {j : Fin K} {ξ : Record K}
  {p δ B C c c' D e : ℝ} {a : Mark R → ℝ}
  {F G : Form ↥(slab s w R)}

/-- Common price, paid on both sides of a pair. -/
def Gauge (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (j : Fin K) (a : Mark R → ℝ) (F : Form ↥(slab s w R)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ I I' : Mark R, norm 4 (Lift.block site m J Λ (I.label s w) (I'.label s w) j
    (value F)) ≤ c * (a I * a I')

namespace Gauge

variable (h : Gauge site m J Λ j a F c)

theorem zero : Gauge site m J Λ j a 0 0 := by
  refine ⟨le_rfl,fun I I' => ?_⟩
  have h₁ : Lift.block site m J Λ (I.label s w) (I'.label s w) j
      (value 0) = 0 := by
    ext x y
    simp [Lift.block,raise,value]
  rw [h₁,Schatten.norm_zero (by norm_num),zero_mul]

include h

theorem mono (ha : ∀ I, 0 ≤ a I) (hc : c ≤ c') : Gauge site m J Λ j a F c' :=
  ⟨h.1.trans hc,fun I I' => (h.2 I I').trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (ha I) (ha I')))⟩

theorem add (h' : Gauge site m J Λ j a G c') : Gauge site m J Λ j a (F+G) (c+c') := by
  refine ⟨add_nonneg h.1 h'.1,fun I I' => ?_⟩
  rw [show value (F+G) = fun x y => value F x y + value G x y from rfl,
    Lift.block,raise_add,add_mul]
  exact (norm_add_le (by norm_num) _ _).trans (add_le_add (h.2 I I') (h'.2 I I'))

theorem sub (h' : Gauge site m J Λ j a G c') : Gauge site m J Λ j a (F-G) (c+c') := by
  have h₁ : value (F-G) = fun x y => value F x y - value G x y := by
    funext x y
    exact Table.Partition.Series.sub_apply _ _ _
  refine ⟨add_nonneg h.1 h'.1,fun I I' => ?_⟩
  rw [h₁,Lift.block,raise_sub,add_mul]
  exact (Schatten.norm_sub_le (by norm_num) _ _).trans (add_le_add (h.2 I I') (h'.2 I I'))

theorem scale (t : ℝ) : Gauge site m J Λ j a (scalar t * F) (|t| * c) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,fun I I' => ?_⟩
  rw [funext fun x => funext (Pair.value_scalar t F x),Lift.block,raise_smul,
    Schatten.norm_smul (by norm_num),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 I I') (abs_nonneg _)

theorem congr (he : ∀ x y : Entry ↥(slab s w R), x.1 ≤ J → y.1 ≤ J → value F x y = value G x y) :
    Gauge site m J Λ j a G c := by
  refine ⟨h.1,fun I I' => ?_⟩
  refine le_trans (le_of_eq (congrArg (norm 4) ?_)) (h.2 I I')
  ext x y
  simp only [Lift.block,raise,of_apply,he (Report.table x) (Report.table y) (Nat.le_of_lt_succ x.1.isLt)
    (Nat.le_of_lt_succ y.1.isLt)]

theorem flip : Gauge site m J Λ j a (turn F) c := by
  refine ⟨h.1,fun I I' => ?_⟩
  have h₁ : Lift.block site m J Λ (I.label s w) (I'.label s w) j (value (turn F)) =
      (Lift.block site m J Λ (I'.label s w) (I.label s w) j (value F))ᵀ := by
    ext x y
    simp only [Lift.block,raise,of_apply,Pair.value_turn,transpose_apply,and_comm,
      mul_comm (labelWeight _ _ _ _ _ _ _ _ x)]
  rw [h₁,Schatten.norm_transpose (by norm_num),mul_comm (a I)]
  exact h.2 I' I

end Gauge

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
