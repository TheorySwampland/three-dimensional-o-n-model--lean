module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series
import Mathlib.Tactic.Abel

/-! Sum the two measured columns in the original order of the border. Their lower entries vanish identically before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ

theorem coordinates {I : Type} {y : ℕ → I → ℝ} {z : I → ℝ}
    (h : ∀ i, HasSum (fun j => y j i) (z i)) : HasSum y z := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Finset.sum_apply]
  exact h i

omit [DiscreteMeasurableSpace κ] [DiscreteMeasurableSpace ι] in
theorem column_sum {b : ℕ → ℝ} {A : ℕ → Table.Map (κ × ι)}
    {V : κ × ι → ℝ} (h : ∀ i l, HasSum (fun j => b j * A j (i,l)) (V (i,l))) (x : ι → ℝ) :
    HasSum (fun j => b j • Flow.matrix (A j) x) (fun i => ∑ l, V (i,l) * x l) := by
  refine coordinates fun i => ?_
  refine (hasSum_sum (s := Finset.univ) fun l _ => (h i l).mul_right (x l)).congr_fun
    fun j => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Flow.apply_eq_sum,Flow.entry_matrix,Finset.mul_sum,mul_assoc]

theorem static_difference (l : Fin 2 → κ → ℝ) (A : κ × κ → ℝ) (B : κ × Fin 2 → ℝ)
    (x : X₀) :
    Boundary.inject (fun i => ∑ j, A (i,j) * Boundary.top x j) - Boundary.inject (fun i => ∑ d, B (i,d) * Boundary.bottom x d) =
      Flow.borderBase l x - Flow.border l (Flow.bounded (Sum.elim A B)) x := by
  have h₀ : Flow.border l 0 = Flow.borderBase l := by rw [Flow.border,map_zero,add_zero]
  rw [← h₀,Boundary.inject_val,Boundary.inject_val]
  funext i
  rcases i with i|d
  · rw [Pi.sub_apply,Sum.elim_inl,Sum.elim_inl,Pi.sub_apply,Flow.border_upper,Flow.border_upper]
    have hz (p) : (0 : Table.Map ((κ × κ) ⊕ (κ × Fin 2))) p = 0 := rfl
    simp only [hz,zero_mul,Finset.sum_const_zero,sub_zero,add_zero,
      Flow.bounded_finite,Sum.elim_inl,Sum.elim_inr]
    change (∑ j, A (i,j) * x (.inl j)) - (∑ d, B (i,d) * x (.inr d)) = _
    abel
  rw [Pi.sub_apply,Sum.elim_inr,Sum.elim_inr,Pi.sub_apply,Flow.border_lower,Flow.border_lower,
    sub_self,sub_self]

theorem blocks {b c : ℕ → ℝ} {A : ℕ → Table.Map (κ × κ)} {B : ℕ → Table.Map (κ × Fin 2)}
    {P : κ × κ → ℝ} {Z : κ × Fin 2 → ℝ}
    (hp : ∀ i j, HasSum (fun n => b n * A n (i,j)) (P (i,j)))
    (hz : ∀ i d, HasSum (fun n => c n * B n (i,d)) (Z (i,d)))
    (l : Fin 2 → κ → ℝ) (x : X₀) :
    HasSum (fun n => (b n • Boundary.embed (Flow.matrix (A n))) x - (c n • Boundary.center (B n)) x)
      (Flow.borderBase l x - Flow.border l (Flow.bounded (Sum.elim P Z)) x) := by
  rw [← static_difference]
  refine ((Boundary.inject.hasSum (column_sum hp (Boundary.top x))).sub
    (Boundary.inject.hasSum (column_sum hz (Boundary.bottom x)))).congr_fun fun n => ?_
  rw [map_smul,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
