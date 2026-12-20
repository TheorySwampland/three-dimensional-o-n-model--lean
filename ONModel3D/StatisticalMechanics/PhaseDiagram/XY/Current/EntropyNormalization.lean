module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyLocal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finiteness of the local partition sum. Sum over the pairings using
their probability law. Summing over the numbering of each pair of
currents then leaves two convergent factorial series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {S : Finset Site} {β : ℝ}

theorem summable_tapeWeight (hβ : 0 ≤ β) (E : Type) [Fintype E] :
    Summable fun u : E → BondTape => weight (fun _ => β/2) (fun e => (u e).1) := by
  let A := fun _ : Arrow E => β/2
  let W := fun u : E → BondTape => weight (fun _ => β/2) (fun e => (u e).1)
  have hw : ∀ m, 0 ≤ weight A m := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hp := (summable_weight A).mul_of_nonneg (summable_weight A) hw hw
  have ht (p : (Arrow E → ℕ) × (Arrow E → ℕ)) :
      HasSum (fun t => (W ∘ tagEquiv E) ⟨p,t⟩) (weight A p.1 * weight A p.2) := by
    have hs := (hasSum_real_atom (independent (joint p.1 p.2)).toMeasure).mul_left
      (weight A p.1 * weight A p.2)
    rw [mul_one] at hs
    apply hs.congr_fun
    intro t
    have he (e : E) : (tag (t e)).1 = count p.1 e + count p.2 e := sum_joint _ _ e
    change weight (fun _ => β/2) (fun e => (tag (t e)).1) = _
    rw [funext he]
    exact (pair_weight (fun _ : E => β) p.1 p.2 t).symm
  apply (tagEquiv E).summable_iff.mp
  have hn : ∀ p, 0 ≤ (W ∘ tagEquiv E) p :=
    fun _ => weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _
  refine (summable_sigma_of_nonneg hn).mpr ⟨fun p => (ht p).summable,?_⟩
  exact hp.congr fun p => (ht p).tsum_eq.symm

theorem localWeight_le (hβ : 0 ≤ β) (q : Interface S) (z : Region S S) :
    localWeight β q z ≤ weight (fun _ => β/2) (fun e => (z.1 e).1) *
      (boxPairingKernel (Finset.Subset.refl S) (joinTape q z.1)).real {z.2} := by
  unfold localWeight
  split
  · rename_i hv
    rw [boxPairingKernel_mass]
    exact le_of_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun x _ => (siteLaw_mass (hv.2 x)).symm))
  · exact mul_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _) measureReal_nonneg

theorem summable_localWeight (hβ : 0 ≤ β) (q : Interface S) :
    Summable (localWeight β q) := by
  let W := fun u : RegionTape S => weight (fun _ => β/2) (fun e => (u e).1)
  let F := fun z : Region S S =>
    W z.1 * (boxPairingKernel (Finset.Subset.refl S) (joinTape q z.1)).real {z.2}
  have hf : 0 ≤ F := fun _ =>
    mul_nonneg (weight_nonneg (fun _ => div_nonneg hβ zero_le_two) _) measureReal_nonneg
  have hs (u : RegionTape S) : HasSum (fun w => F (u,w)) (W u) := by
    simpa only [F,mul_one] using
      (hasSum_real_atom (boxPairingKernel (Finset.Subset.refl S) (joinTape q u))).mul_left (W u)
  have ht : Summable F :=
    (summable_prod_of_nonneg hf).mpr ⟨fun u => (hs u).summable,
      (summable_tapeWeight hβ ↥(internalBonds S)).congr fun u => (hs u).tsum_eq.symm⟩
  exact Summable.of_nonneg_of_le (localWeight_nonneg hβ q) (localWeight_le hβ q) ht

theorem localPartition_pos (hβ : 0 < β) {q : Interface S} (h : ∃ z, LocalValid q z) :
    0 < localPartition β q := by
  obtain ⟨z,hz⟩ := h
  exact (summable_localWeight hβ.le q).tsum_pos (localWeight_nonneg hβ.le q) z
    ((localWeight_pos_iff hβ q z).mpr hz)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
