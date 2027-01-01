module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Abel

/-! Extend a finite scalar identity from local point masses to the same jet of measures at every exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow

open UniqueCFT.Rigidity.Arc (Jet)
open Letter.Period.Magnetic.Recovery Letter.Period.Magnetic.Recovery.Full
open Finset
open scoped Classical
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ} {η : Wide}
    {n : ℕ} {P : Probes n F q} {R : Family → Jet ℂ n}
    (hc : Chart η P R) (u : Values n (Slot.Mass F q))
local notation "J" => Jet ℂ n

include hc

theorem probe {I : Type} [Fintype I] (a b : Family) (d : I → Family) (v : I → J)
    (he : ∀ Y : Slot.Local F q, R (join a Y.val) =
      R (join b Y.val) - ∑ i, R (join (d i) Y.val) * v i) :
    Recovery.pair (P a) u = Recovery.pair (P b) u - ∑ i, Recovery.pair (P (d i)) u * v i := by
  have h i := (normal_test (hc.normal (d i))).mul (v i)
  have hs := Normal.sum h
  have hn : Normal (tests F q) (fun x => testAt (P b) x - ∑ i, testAt (P (d i)) x * v i) := by
    intro L
    obtain ⟨c,hc',hc₁⟩ := normal_test (hc.normal b) L
    obtain ⟨e,he',he₁⟩ := hs L
    exact ⟨c-e,Submodule.sub_mem _ hc' he',fun x => by
      rw [map_sub,hc₁,he₁,_root_.sub_apply]⟩
  have hu := (normal_test (hc.normal a)).ext hn (points F q η) fun Y => by
    simp only [hc.point_eq,he Y]
  simp only [pair_sum,hu,sub_mul,sum_sub_distrib,sum_mul]
  refine congrArg (fun z : J => (∑ j, testAt (P b) (u j) * basis n j) - z) ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
