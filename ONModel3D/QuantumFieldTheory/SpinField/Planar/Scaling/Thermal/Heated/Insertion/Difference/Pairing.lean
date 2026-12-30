module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Word

/-! The mirror pairing of a transverse difference of a bond is at most the
prediction of the bond times the prediction of the double difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open StatisticalMechanics.PhaseDiagram
open Dose.Prediction (Clear)
open Detect (Row prediction)

variable {β C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The bond after the reflection sits at the mirror distance. -/
private theorem bond_mirror (μ : ProbabilityMeasure (SpinConfiguration 2)) (d i : Fin 3) (t : ℤ)
    (σ : SpinConfiguration 2) : centered μ d (σ ∘ axisReflection i t) =
      move (Pi.single i (if d = i then t - 1 else t)) (centered μ d) σ := by
  have h₀ : axisReflection i t (0 : Site) = Pi.single i t := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [axisReflection]
    simp [axisReflection,hj]
  by_cases hd : d = i
  · subst hd
    have h₁ : axisReflection d t (Pi.single d 1 : Site) = Pi.single d (t-1) := by
      funext j
      by_cases hj : j = d
      · subst hj; simp [axisReflection]
      simp [axisReflection,hj]
    have h₂ : (Pi.single d (t-1) : Site) + Pi.single d 1 = Pi.single d t := by
      rw [← Pi.single_add]
      congr 1
      ring
    simp only [move,centered,bondValue_apply,target,Function.comp_apply,moveSpin,zero_add,add_zero,
      h₀,h₁,ite_eq_left,h₂]
    rw [real_inner_comm]
  have h₁ : axisReflection i t (Pi.single d 1 : Site) = Pi.single i t + Pi.single d 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [axisReflection,Pi.single_eq_of_ne (Ne.symm hd)]
    simp [axisReflection,hj]
  simp only [move,centered,bondValue_apply,target,Function.comp_apply,moveSpin,zero_add,add_zero,
    h₀,h₁,ite_eq_right hd]

theorem pairing_bound (hν : Row β ν) (hI : ∀ V, Interior β V C ν) (d : Fin 3) (α : Fin 3 → ℕ)
    {i : Fin 3} (hα : α i = 0) {t r : ℕ} (hr : 1 + 2 * order α ≤ r) (ht : 8*r + 2 < t) :
    |pairing ν i (several α (centered ν d)) t| ≤ (C * prediction β (centered ν d) r) *
      (C * prediction β (several (α+α) (centered ν d)) r) := by
  let X := centered ν d
  have hX : Continuous X := centered_continuous ν d
  let y : Site := Pi.single i (if d = i then -(t:ℤ) - 1 else -(t:ℤ))
  have hY : Continuous (move y X) := move_continuous hX y
  have hm : (fun τ => X (τ ∘ axisReflection i (-(t:ℤ)))) = move y X :=
    funext (bond_mirror ν d i (-(t:ℤ)))
  let a : Site := (-fun j => (α j : ℤ)) + y
  let G := several (α+α) X
  have hG : Continuous G := several_continuous hX _
  have he : |pairing ν i (several α X) t| = |∫ σ, X σ * move a G σ ∂ν.toMeasure| := by
    rw [pairing]
    simp only [several_mirror α hα,hm]
    rw [several_parts hν hX (several_continuous hY α),several_add,← several_move,move_move]
  rw [he]
  have hn : (t:ℝ) ≤ ‖a‖ := by
    have hai : (t:ℤ) ≤ |a i| := by
      change (t:ℤ) ≤ |-(α i : ℤ) + y i|
      simp only [y,hα,Pi.single_eq_same]
      split_ifs <;> rw [le_abs] <;> right <;> push_cast <;> omega
    have h₁ := norm_le_pi_norm a i
    rw [Int.norm_eq_abs] at h₁
    refine le_trans ?_ h₁
    exact_mod_cast hai
  let z : Fin 2 → Site := ![0,a]
  let F : Fin 2 → Observable := ![X,G]
  have hz : Clear z (fun _ => r) Finset.univ := by
    have hd' : dist (z 0) (z 1) = ‖a‖ := by simp [z]
    have hb : 4*(r:ℝ) + 4*(r:ℝ) + 2 < ‖a‖ := by
      refine lt_of_lt_of_le ?_ hn
      exact_mod_cast (by omega : 4*r + 4*r + 2 < t)
    intro j _
    refine ⟨by change 0 < r; omega,fun l hjl => ?_⟩
    fin_cases j <;> fin_cases l
    · exact (hjl rfl).elim
    · exact hb.trans_eq hd'.symm
    · exact hb.trans_eq (by rw [dist_comm]; exact hd'.symm)
    exact (hjl rfl).elim
  have hdep (j) : DependsOn (F j) (box r : Set Site) := by
    fin_cases j
    · exact dependsOn_box_mono (by omega) (centered_depends ν d)
    refine dependsOn_box_mono ?_ (several_depends (centered_depends ν d) (α+α))
    simp only [order,Pi.add_apply] at hr ⊢
    omega
  have hbd (j) : IsBoundedObservable (F j) := by
    fin_cases j
    · exact .of_continuous hX
    exact .of_continuous hG
  have h := (hI (Finset.univ.biUnion fun j => StatisticalMechanics.move (z j) (box (4*r)))).bound
    hz (fun j => Finset.subset_biUnion_of_mem
      (fun j => StatisticalMechanics.move (z j) (box (4*r))) (Finset.mem_univ j)) hbd hdep
  simp only [Fin.prod_univ_two] at h
  have hz₀ (σ) : F 0 (moveSpin (z 0) σ) = X σ := congrFun (move_zero X) σ
  simp only [hz₀] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
