module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cut.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Ring

/-! Apply the cutoff to the actual coarse-lattice distance. Its first
step omits the central site, and each successive difference reads
only its stated distance band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Equator.Window.Prediction (gap gap_cast gap_self)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def filtered (I : Finset Site) (u : Site → X) (i : Site) (n : ℕ) : X :=
  ∑ j ∈ I, cut n (gap i j) • u j

theorem filtered_zero (I : Finset Site) (u : Site → X) (i : Site) :
    filtered I u i 0 = ∑ j ∈ I.erase i, u j := by
  have he : I.erase i = I.filter fun j => j ≠ i := by
    ext j
    simp [and_comm]
  rw [filtered,he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h,gap_self,cut_zero]
  · have hg : gap i j ≠ 0 := by
      intro hz
      have hd : (gap i j:ℝ) = 0 := by exact_mod_cast hz
      rw [gap_cast,dist_eq_zero] at hd
      exact h hd
    simp [h,hg,cut_zero]

theorem filtered_end (u : Site → X) {m : ℕ} {i : Site} (hi : i ∈ box m) :
    filtered (box m) u i (width m) = 0 := by
  unfold filtered
  apply Finset.sum_eq_zero
  intro j hj
  have hd : (gap i j:ℝ) ≤ 2*(m:ℝ) := by
    rw [gap_cast,dist_eq_norm]
    exact (norm_sub_le j i).trans ((add_le_add (Critical.mem_box_norm.mp hj)
      (Critical.mem_box_norm.mp hi)).trans_eq (by ring))
  have hn : gap i j ≤ 2*m := by exact_mod_cast hd
  rw [cut_eq_zero (hn.trans (by unfold width; omega)),zero_smul]

theorem filtered_step (I : Finset Site) (u : Site → X) (i : Site) (n : ℕ) :
    filtered I u i n - filtered I u i (n+1) =
      ∑ j ∈ I with n < gap i j ∧ gap i j ≤ 2*(n+1),
        (cut n (gap i j) - cut (n+1) (gap i j)) • u j := by
  rw [filtered,filtered,← Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_smul]
  split_ifs with ht
  · rfl
  · by_cases h : gap i j ≤ n
    · rw [cut_eq_zero h,cut_eq_zero (h.trans (Nat.le_succ n)),sub_self,zero_smul]
    · have hd : 2*(n+1) < gap i j := by omega
      rw [cut_same hd,sub_self,zero_smul]

theorem filtered_congr {I : Finset Site} {u v : Site → X} {i : Site} {n : ℕ}
    (h : ∀ j ∈ I, n < gap i j → u j = v j) :
    filtered I u i n = filtered I v i n := by
  unfold filtered
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hnear : gap i j ≤ n
  · rw [cut_eq_zero hnear,zero_smul,zero_smul]
  · rw [h j hj (Nat.lt_of_not_ge hnear)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
