module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The far observations can be replaced by the nearest separating
layer. All subsequent readings then take place in the interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics
open UniqueCFT.Entropy (Submodular cmi_chain cmi_symm)
open LayerBridge.Surface (InRegion)
open Equator
open Equator.Prior (cmi entropy)
open Equator.Window.Ramp (truth)
open Stress.Fixed.Construction.Displacement.Report (Layer.Ramp.neighbors)

variable (β : ℝ)
variable {n : ℕ} {V N U J P Q : Finset Site}

/-- Entropy of the spins of the free cube, for arbitrary finite sets. -/
def total (n : ℕ) (A : Finset Site) : ℝ := entropy (sample β n) (A ∩ box n)

theorem total_submodular (n : ℕ) : Submodular (total β n) := Volume.submodular β n

theorem total_cmi (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) :
    UniqueCFT.Entropy.cmi (total β n) P J Q = cmi (sample β n) J P Q := by
  have h (A : Finset Site) (ha : A ⊆ box n) : total β n A = entropy (sample β n) A :=
    congrArg _ (inter_eq_left.mpr ha)
  unfold UniqueCFT.Entropy.cmi cmi
  rw [h _ (union_subset hp hj),h _ (union_subset hj hq),h _ hj,
    h _ (union_subset (union_subset hp hj) hq),union_comm P J]
  ring

theorem reduce (hV : neighborhood V ⊆ N) (hN : N ⊆ box n) (hj : J ⊆ box n) (hP : P ⊆ V)
    (hq : Q ⊆ box n) (hQ : Disjoint Q V) :
    cmi (sample β n) J P Q ≤ cmi (sample β n) (J ∩ N) P (N \ V) := by
  have hvn : V ⊆ N := (subset_neighborhood V).trans hV
  have hp : P ⊆ box n := hP.trans (hvn.trans hN)
  have hj' : J ∩ N ⊆ box n := inter_subset_left.trans hj
  have he : N \ V ⊆ box n := sdiff_subset.trans hN
  have hf : J \ N ∪ Q ⊆ box n := union_subset (sdiff_subset.trans hj) hq
  have hs := total_submodular β n
  have h₁ : Disjoint P (N \ V ∪ (J \ N ∪ Q)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hv := hP hx
    rcases mem_union.mp hy with hy|hy
    · exact (mem_sdiff.mp hy).2 hv
    rcases mem_union.mp hy with hy|hy
    · exact (mem_sdiff.mp hy).2 (hvn hv)
    exact disjoint_left.mp hQ hy hv
  rw [← total_cmi β hj hp hq,← total_cmi β hj' hp he]
  have h₂ := hs.cmi_le_chain (A := P) (B := J ∩ N) (C := J \ N) (D := Q) (by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact ((mem_sdiff.mp hy).2 (hvn (hP hx))).elim)
  rw [union_comm (J ∩ N),sdiff_union_inter] at h₂
  have h₃ := hs.cmi_mono (B := J ∩ N) (Subset.refl P)
    (subset_union_right : J \ N ∪ Q ⊆ N \ V ∪ (J \ N ∪ Q)) h₁
  have h₄ := cmi_chain (total β n) P (J ∩ N) (N \ V) (J \ N ∪ Q)
  have h₅ : UniqueCFT.Entropy.cmi (total β n) P (J ∩ N ∪ N \ V) (J \ N ∪ Q) = 0 := by
    rw [total_cmi β (union_subset hj' he) hp hf]
    refine cmi_zero β (V := V) (union_subset hj' he) hp hf ?_ hP ?_
    · refine hV.trans fun x hx => ?_
      by_cases hv : x ∈ V
      · exact mem_union_left _ hv
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,hv⟩))
    exact disjoint_union_left.mpr ⟨disjoint_left.mpr fun x hx hv => (mem_sdiff.mp hx).2 (hvn hv),hQ⟩
  linarith only [h₂,h₃,h₄,h₅]

/-- Away from the wall the information is the one of the window table. -/
theorem local_cmi (hu : neighborhood U ⊆ box n) (X : ℝ) (hj : J ⊆ U) (hp : P ⊆ U) (hq : Q ⊆ U) :
    cmi (sample β n) J P Q = UniqueCFT.Entropy.cmi (Window.Ramp.Shell.H (sample β n) X U)
      (truth P) (truth J) (truth Q) := by
  have hr : InRegion β U (sample β n) := Detect.Window.Ramp.Budget.Density.in_region _ hu
  have h (A : Finset Site) (ha : A ⊆ U) :
      Window.Ramp.Shell.H (sample β n) X U (truth A) = entropy (sample β n) A :=
    (Detect.Window.Ramp.Shell.spin_entropy hr X ha).trans
      (Volume.entropy_interior β ((Layer.Ramp.neighbors ha).trans hu)).symm
  unfold UniqueCFT.Entropy.cmi cmi
  simp only [← Window.Ramp.truth_union]
  rw [h _ (union_subset hp hj),h _ (union_subset hj hq),h _ hj,
    h _ (union_subset (union_subset hp hj) hq),union_comm P J]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
