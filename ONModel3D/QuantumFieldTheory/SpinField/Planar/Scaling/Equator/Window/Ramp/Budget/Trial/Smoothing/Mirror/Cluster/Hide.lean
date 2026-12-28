module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Average

/-! # Averaging signs private to a single observation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Uncolored (merge merge_sum)
variable {V : Type} [Fintype V] [DecidableEq V]
    {K L S T : Finset V} {P Q : Pattern.Test V}

theorem hide_reads (h : Pattern.Reads K L P) (S T : Finset V) :
    Pattern.Reads (K ∩ S) (L ∩ T) (hide S T P) := by
  intro u v u' v' hu hv
  apply congrArg (· / (Fintype.card (V → Bool) : ℝ)^2)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => h _ _ _ _ ?_ ?_
  · intro i hi
    by_cases hs : i ∈ S <;> simp only [merge,hs,ite_true,ite_false]
    exact hu _ (Finset.mem_inter.mpr ⟨hi,hs⟩)
  intro i hi
  by_cases ht : i ∈ T <;> simp only [merge,ht,ite_true,ite_false]
  exact hv _ (Finset.mem_inter.mpr ⟨hi,ht⟩)

omit [Fintype V] in
theorem merge_neg (S : Finset V) (u v : V → Bool) :
    merge S (fun i => !(u i)) (fun i => !(v i)) = fun i => !(merge S u v i) := by
  funext i
  by_cases hi : i ∈ S <;> simp [merge,hi]


theorem hide_symmetric (h : Pattern.Symmetric P) (S T : Finset V) :
    Pattern.Symmetric (hide S T P) := by
  intro u v
  have he : Function.Involutive (fun s : V → Bool => fun i => !(s i)) := by
    intro s
    funext i
    exact Bool.not_not _
  apply congrArg (· / (Fintype.card (V → Bool) : ℝ)^2)
  symm
  refine Fintype.sum_equiv he.toPerm _ _ fun s =>
    Fintype.sum_equiv he.toPerm _ _ fun t => ?_
  simp only [Function.Involutive.coe_toPerm, merge_neg, h _ _]

theorem hide_one (S T : Finset V) (u v : V → Bool) :
    hide S T (fun _ _ => 1) u v = 1 := by
  unfold hide
  rw [Pattern.sum_constant,one_mul]
  exact div_self (Pattern.entries_pos V).ne'

theorem sum_hide {ι : Type} [Fintype ι] (S T : Finset V)
    (H : ι → Pattern.Test V) {C : ℝ} (hh : ∀ s t, ∑ i, |H i s t| ≤ C) (u v : V → Bool) :
    (∑ i, |hide S T (H i) u v|) ≤ C := by
  refine le_trans ?_ (Pattern.sum_mean_le (fun i s t =>
    H i (merge S u s) (merge T v t)) (fun _ _ => hh _ _))
  apply Finset.sum_le_sum
  intro i _
  rw [hide,abs_div,abs_of_pos (show (0 : ℝ) < (Fintype.card (V → Bool) : ℝ)^2 by positivity)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..)) (Pattern.entries_pos V).le

theorem hide_weight (P : Pattern.Test V) (S T : Finset V) :
    (∑ u, ∑ v, hide S T P u v) = ∑ u, ∑ v, P u v := by
  simp only [hide,← Finset.sum_div]
  apply (div_eq_iff (Pattern.entries_pos V).ne').mpr
  have h (u : V → Bool) :
      (∑ v, ∑ s, ∑ t, P (merge S u s) (merge T v t)) =
        (Fintype.card (V → Bool) : ℝ) * ∑ s, ∑ v, P (merge S u s) v := by
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => merge_sum T _
  simp only [h,← Finset.mul_sum]
  rw [merge_sum S (fun s => ∑ v, P s v), ← mul_assoc, ← sq, mul_comm]
  rfl

theorem hide_sum (P : Pattern.Test V) (hQ : Pattern.Reads S T Q) :
    (∑ u, ∑ v, hide S T P u v * Q u v) = ∑ u, ∑ v, P u v * Q u v := by
  refine Eq.trans ?_ (hide_weight (fun u v => P u v * Q u v) S T)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [hide,div_mul_eq_mul_div,Finset.sum_mul]
  apply congrArg (· / (Fintype.card (V → Bool) : ℝ)^2)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    congrArg (_ * ·) (hQ _ _ _ _ ?_ ?_)
  · exact fun i hi => (ite_eq_left hi).symm
  exact fun i hi => (ite_eq_left hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
