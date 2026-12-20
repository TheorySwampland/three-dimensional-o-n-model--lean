module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Passage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Single
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Stationary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Insert
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Parity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SourceLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.AnchorLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Propagation

/-! The scalar free and positive bond readings coincide. The
sourceless current law is ergodic, so a positive red bridge probability
would force all blue bridge probabilities to vanish. Spatial averaging
of the switched two-source laws rules this out. See scalar-phase/README.md
(11)–(20). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ}

theorem law_stationary (hb : 0 < β) (z : Site) :
    MeasurePreserving (shiftNet z) (law hb) (law hb) :=
  shiftNet_preserving (line_stationary true hb (current_cylinder true hb) z)
    (line_stationary false hb (current_cylinder false hb) z)

theorem law_ergodic (hb : 0 < β) (A : Set Net) (ha : MeasurableSet A)
    (hi : ∀ z, shiftNet z ⁻¹' A = A) : law hb A = 0 ∨ law hb A = 1 :=
  net_zero_one (line_stationary true hb (current_cylinder true hb))
    (line_stationary false hb (current_cylinder false hb))
    (line_mixing true hb (current_cylinder true hb))
    (line_mixing false hb (current_cylinder false hb)) ha hi

theorem red_null (hb : 0 < β) (i : Fin 3) : law hb (Red (0,i)) = 0 := by
  by_contra hn
  have ht := law_stationary hb
  have he := law_ergodic hb
  have hg := ae_network (law hb) ht he
    (open_box true hb (current_cylinder true hb) (current false hb))
  have hblue := blue_null_of_red (law hb) he hg (ae_joint_even hb)
    ⟨(0,i),pos_iff_ne_zero.mpr hn⟩ (0,i)
  refine hn (anchor_null (law hb) ht hg i ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (blue_average hb (0,i) hblue) ?_ ?_
  · exact fun _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => measureReal_nonneg) (sq_nonneg _)
  · exact fun l => average_mono l (across_le hb (0,i))

theorem single_le (hb : 0 < β) (i : Fin 3) :
    (law hb).real (pin (0,i) (1,0)) ≤ (law hb).real (pin (0,i) (0,1)) := by
  let e : LatticeBond := (0,i)
  let A := {ω | (broken e ω).Reachable e.1 (target e)}
  have hr : pin e (1,0) ≤ᵐ[law hb] A ∩ pin e (1,0) := by
    have hn : ∀ᵐ ω ∂law hb, ω ∉ Red e := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using red_null hb i
    filter_upwards [ae_joint_even hb,hn] with ω hω hu
    intro hp
    have hf : ω.1 e = 1 ∧ ω.2 e = 0 := Prod.mk.inj (show ticket e ω = (1,0) from hp)
    exact ⟨by_contra (fun hc => hu (red_of_cut hω.1 hf.1 hf.2 hc)),hp⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hr)).trans ((bypass hb e).trans_le
    (measureReal_mono Set.inter_subset_right))

theorem bond_equal (hb : 0 < β) (i : Fin 3) :
    readings (free β) (bondValue 1 (0,i)) = readings (plus β) (bondValue 1 (0,i)) := by
  refine le_antisymm ?_ ?_
  · rw [← pair_bond]
    exact pair_le_plus hb.le (free_gibbs hb.le) _ _
  · have h := sub_nonpos.mpr (single_le hb i)
    rw [single_gap hb _] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hb)

theorem mean_equal (hb : 0 < β) : meanBondSum (free β) = meanBondSum (plus β) := by
  rw [meanBondSum_eq (free_stationary hb.le) 0,meanBondSum_eq (plus_stationary hb.le) 0]
  exact Finset.sum_congr rfl fun i _ => bond_equal hb i

theorem ergodic_length (hb : 0 < β) {ν : State} (he : IsErgodicGibbsState β ν) :
    ‖magnetization ν‖ = spontaneousMagnetization 1 β :=
  length_of_energy hb he (mean_equal hb)

theorem stationary_kernel (hb : 0 < β) {ν : State}
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    ∀ x, spinTwoPoint ν x = spinTwoPoint (plus β) x :=
  twoPoint_eq_of_energy hb ht hg (mean_eq_of_free_plus hb ht hg
    (energy_le_plus hb.le ht hg) (mean_equal hb))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
