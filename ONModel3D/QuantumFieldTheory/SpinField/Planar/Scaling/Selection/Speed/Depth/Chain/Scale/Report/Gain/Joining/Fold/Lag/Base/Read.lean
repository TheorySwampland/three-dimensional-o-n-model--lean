module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every normalization uses the actual ordered leg list. The number of factors is bounded by the finite frame, independently of the spatial radius. -/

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

def markPower (k n : ℕ) := n+power k*n

include hq ha hm hr in
theorem marked
    (h : ∀ i : Index u, let d := (u.get i).2.1
      (table hp (pairSites d) x).price (Kernel.reveal id) k 2 ≤ M^2 ∧
      Panel.RealLeg q a d M)
    (v : ↥(sites j u) → A) :
    testNorm k 1 (Relay.marked a U s j u x v) ≤ M^markPower k u.length := by
  have hM : 0 ≤ M := le_trans (by norm_num) hm
  have ht : |product j u a v| ≤ M^u.length := by
    rw [product,Finset.abs_prod]
    refine (prod_le_prod₀ (g := fun _ => M) (fun _ _ => abs_nonneg _) fun _ _ => ha _ _).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin]
  have hu (i : Index u) := reciprocal_price hp hq hm hr ha (h i).1 (h i).2
  rw [Relay.marked,test_scale,markPower,pow_add,pow_mul,Lag.normalize]
  refine mul_le_mul ht ?_ (apply_nonneg ..) (pow_nonneg hM _)
  simpa only [prod_const,card_univ,Index,Fintype.card_fin] using!
    WordJet.prod_le (test_one k 1).le univ
      (fun i : Index u => reciprocal (Profile.test U s (-(j:ℤ))
        (pairTest a (u.get i).2.1)) x)
      (B := fun _ => M^power k) (fun i _ => hu i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
