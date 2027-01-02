module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single sparse pair gives the full actual inverse and its fixed-order norm. No shift of the reference measure is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}
open TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ}
    {L : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {S : Finset Site} {x y : X} {a : Fin 2 → A → ℝ} {u : List Signal.Mark}
open Relay.Truncate
open Survey (Index)
variable [MeasurableSpace A] {q : Letters A}
    (hp : Baseline U s (-(j:ℤ)))
    (hq : ∀ S v, Selection.Path.origin (U (-(j:ℤ)) S v s) = entries q S v)
    (hm : 2 ≤ M) (hr : Profile.rootCost k ≤ M)
    (ha : ∀ i z, |a i z| ≤ M)

omit [MeasurableSpace A] in
include ha hm in
theorem pair (h : (table hp (pairSites d) x).price (Kernel.reveal id) k 2 ≤ M^2) :
    testNorm k 1 (Profile.test U s (-(j:ℤ)) (pairTest a d) x) ≤ M^3 := by
  have hM : 0 ≤ M := le_trans (by norm_num) hm
  rw [← table_raw hp,show M^3=M*M^2 from pow_succ' ..]
  let Q := table hp (pairSites d) x
  refine law_cost hM h (uniform (baseline Q) (sq_nonneg _) fun v => ?_)
  rw [testNorm,radius_C,realNorm_eq,pairTest,abs_mul,sq]
  exact mul_le_mul (ha _ _) (ha _ _) (abs_nonneg _) hM

include hq ha hm hr in
theorem reciprocal_price
    (h : (table hp (pairSites d) x).price (Kernel.reveal id) k 2 ≤ M^2)
    (hf : Panel.RealLeg q a d M) :
    testNorm k 1 (reciprocal (Profile.test U s (-(j:ℤ)) (pairTest a d)) x) ≤
      M^power k := by
  have ht := pair hp hm ha h
  refine le_trans (Panel.inverse_bound x (Profile.test_graded _ _ _ _) ?_ ?_ ht) (fee hm hr)
  · rw [base_test hq]
    exact hf.1
  rw [base_test hq]
  exact hf.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
