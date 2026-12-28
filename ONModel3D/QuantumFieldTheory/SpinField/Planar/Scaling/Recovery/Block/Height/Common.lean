module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Select

/-! One observation panel works for every center and every history
of disclosed centers, with an explicit bound on the number of histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}

variable {ν : Ramp.Channel.State} {d ε : ℝ}

theorem measurable_score (ν : Ramp.Channel.State) (hr : 0 < r)
    (L : ℝ) (n : ℕ) (k : Choice T) : Measurable (score (n := n) ν r L k) := by
  have he : move k.1.val (box (2*r)) ⊆ move k.1.val (box (7*r)) := inside (by omega)
  exact measurable_cost (resamples k.1.val hr) (inside (by omega))
    (local_wall k.1.val hr) (inter_subset_right.trans he) (inter_subset_right.trans he)
    (fun z _ => measurable_weight r n L z) (boxSum ν r)

/-- This one panel serves every order of disclosure. -/
theorem common (hc : T.card ≤ m) (ht : Cover.bounded T r) (hr : 0 < r)
    (hL : 1 ≤ L) (hd : 0 ≤ d) (hε : 0 < ε) (he : ((m * 2 ^ m : ℕ) : ℝ) * d < ε)
    (h : Band.Offered ν n (cap m n) (Band.margin n) L r (ENNReal.ofReal d)) :
    ∃ Y : Ramp.Panel, Y.Fits (Screen.region T (2*r)) (cap m n * L) ∧ ∀ c ∈ T, ∀ U ⊆ T,
      Screen.cost (Screen.localLaw c r) (boxSum ν r) c r
        (Screen.region U r ∩ move c (box (2*r))) (Screen.clip Y (move c (box (2*r)))) ≤ ε := by
  have hcard : (Fintype.card (Choice T) : ℝ) * d < ε :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choice_bound hc)) hd).trans_lt he
  obtain ⟨p,hp⟩ := select (score (T := T) (n := n) ν r L)
    (measurable_score ν hr L n) hd hcard (bound hc ht hr hL h)
  refine ⟨panel r L p, fits hc (zero_le_one.trans hL) r p, ?_⟩
  intro c hC U hU
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    (hp (⟨c,hC⟩,⟨U,mem_powerset.mpr hU⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
