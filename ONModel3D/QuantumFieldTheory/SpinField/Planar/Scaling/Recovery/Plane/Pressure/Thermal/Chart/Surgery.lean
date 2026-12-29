module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Surgery.Piece
import Mathlib.Tactic.Ring

/-! Restore a finite cut by a covering family of pieces. The edge lists may overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

theorem surgery (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
        (G H : Network V E) (cut : Finset E) (F : I → Finset E),
        (∀ e ∉ cut, G.start e = H.start e ∧ G.stop e = H.stop e) →
        (∀ i, F i ⊆ cut) →
        (∀ e ∈ cut, ∃ i, e ∈ F i) →
        (∀ i, SurgeryPiece G H cut (F i)) →
        |G.value Finset.univ - H.value Finset.univ| ≤ (Fintype.card I : ℝ)*K := by
  classical
  obtain ⟨C,hC⟩ := wall_uniform ht
  let K := max (2*betaChi) (2*C^2)
  refine ⟨K, (mul_nonneg zero_le_two betaChi_pos.le).trans (le_max_left _ _), ?_⟩
  intro V E I _ _ _ _ _ G H cut F hoff hF hcover hpiece
  have hbase : G.value cutᶜ = H.value cutᶜ := by
    unfold value partition
    apply congrArg Real.log
    refine integral_congr_ae (.of_forall fun z => ?_)
    rw [G.weight_sum,H.weight_sum]
    apply congrArg Real.exp
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hs,ht⟩ := hoff e (Finset.mem_compl.mp he)
    rw [hs,ht]
  let active (s : Finset I) : Finset E := cutᶜ ∪ s.biUnion F
  let balance (s : Finset I) : ℝ := G.value (active s) - H.value (active s)
  have hadd (s : Finset I) (i : I) : active (insert i s) = active s ∪ F i := by
    simp only [active, Finset.biUnion_insert, Finset.union_left_comm,
      Finset.union_comm]
  have hin (s : Finset I) : |balance s| ≤ (s.card : ℝ) * K := by
    induction s using Finset.induction_on with
    | empty => simp [balance, active, hbase]
    | @insert i s hi ih =>
      have hp := surgery_piece (A := active s) hC (hF i) Finset.subset_union_left (hpiece i)
      rw [← hadd s i] at hp
      have hstep : |balance (insert i s) - balance s| ≤ K := by
        calc
          _ = |(G.value (active (insert i s)) - G.value (active s)) -
              (H.value (active (insert i s)) - H.value (active s))| := by
            congr 1
            unfold balance
            ring
          _ ≤ _ := hp
      calc
        |balance (insert i s)| = |(balance (insert i s) - balance s) + balance s| := by
          rw [sub_add_cancel]
        _ ≤ |balance (insert i s) - balance s| + |balance s| := abs_add_le _ _
        _ ≤ K + (s.card : ℝ) * K := add_le_add hstep ih
        _ = _ := by rw [Finset.card_insert_of_notMem hi]; push_cast; ring
  have hfull : active Finset.univ = Finset.univ := by
    ext e
    simp only [active, Finset.mem_union, Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ,
      true_and, iff_true]
    by_cases he : e ∈ cut
    · exact Or.inr (hcover e he)
    · exact Or.inl he
  simpa only [balance,hfull,Finset.card_univ] using hin Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network
end
