module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Length
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

import Mathlib.Tactic.Linarith

/-! Recover all stationary two-point readings from the nearest-neighbor
equalities by deleting just the next bond. The last step of the ergodic
argument needs only the box second moment. See scalar-phase/README.md,
sections 6 and 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorPartition_pos boxExteriorExpectation_one
    boxExteriorExpectation_zero boxExteriorSpin_of_mem boxExteriorSpin_of_notMem
    boxExteriorWeight_pos boxBondTarget boxExpectation localSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped InnerProductSpace

variable {β : ℝ} {r : ℕ} {x y z : Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

theorem pair_step (hb : 0 < β) (hg : IsGibbsState β ν) (x : Site) (e : LatticeBond)
    (ha : readings ν (pair x e.1) = readings (plus β) (pair x e.1))
    (hc : readings ν (pair e.1 (target e)) = readings (plus β) (pair e.1 (target e))) :
    readings ν (pair x (target e)) = readings (plus β) (pair x (target e)) := by
  have h := pair_delete hb.le hg x e
  dsimp only at h
  rw [ha,hc] at h
  have h' := le_of_mul_le_mul_right h
    (loss_pos hb.le (abs_readings_pair (plus β) e.1 (target e)))
  unfold loss at h'
  apply le_antisymm (pair_le_plus hb.le hg _ _)
  apply le_of_mul_le_mul_left _ (Real.sinh_pos_iff.mpr hb)
  linarith only [h']

theorem bond_eq_of_energy (hb : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (h : meanBondSum ν = meanBondSum (plus β)) (e : LatticeBond) :
    readings ν (pair e.1 (target e)) = readings (plus β) (pair e.1 (target e)) := by
  rw [meanBondSum_eq ht e.1,meanBondSum_eq (plus_stationary hb) e.1] at h
  rw [pair_bond]
  apply (Finset.sum_eq_sum_iff_of_le ?_).mp h e.2 (Finset.mem_univ _)
  intro i _
  rw [← pair_bond]
  exact pair_le_plus hb hg _ _

theorem energy_le_plus (hb : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    meanBondSum ν ≤ meanBondSum (plus β) := by
  rw [meanBondSum_eq ht 0,meanBondSum_eq (plus_stationary hb) 0]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← pair_bond]
  exact pair_le_plus hb hg _ _

theorem twoPoint_eq_of_energy (hb : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (h : meanBondSum ν = meanBondSum (plus β)) :
    ∀ z, spinTwoPoint ν z = spinTwoPoint (plus β) z := by
  let P (z : Site) := spinTwoPoint ν z = spinTwoPoint (plus β) z
  have he (x : Site) : P x ↔ readings ν (pair 0 x) = readings (plus β) (pair 0 x) := by
    rw [pair_read ht,pair_read (plus_stationary hb.le),sub_zero]
  have hn (x : Site) : P (-x) ↔ P x := by
    simp only [P,spinTwoPoint_neg ht,spinTwoPoint_neg (plus_stationary hb.le)]
  have hs (x : Site) (i : Fin 3) (hx : P x) : P (x + Pi.single i 1) :=
    (he _).mpr (pair_step hb hg 0 (x,i) ((he _).mp hx) (bond_eq_of_energy hb.le ht hg h _))
  have ha (x : Site) (i : Fin 3) : P (x + Pi.single i 1) = P x := by
    refine propext ⟨fun h' => (hn x).mp ?_, hs x i⟩
    simpa only [neg_add,add_assoc,neg_add_cancel,add_zero] using
      hs _ i ((hn _).mpr h')
  intro z
  change P z
  rw [constant_of_add_step P ha z,he,pair_self]
  simp [readings]

theorem length_of_energy (hb : 0 < β) (he : IsErgodicGibbsState β ν)
    (h : meanBondSum (free β) = meanBondSum (plus β)) :
    ‖magnetization ν‖ = spontaneousMagnetization 1 β :=
  length_of_pair hb.le he (twoPoint_eq_of_energy hb he.2.1 he.1
    (mean_eq_of_free_plus hb he.2.1 he.1 (energy_le_plus hb.le he.2.1 he.1) h))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
