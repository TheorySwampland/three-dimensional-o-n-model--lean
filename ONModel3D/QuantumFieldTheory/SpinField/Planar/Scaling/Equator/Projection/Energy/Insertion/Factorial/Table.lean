module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
import Mathlib.Tactic.Positivity

/-! A uniform bound on product vacuum readings controls the vector
norm of every word from a finite table of Gevrey windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Critical.Interaction Critical.Vacuum QFTInfra.Foundation
open QFTInfra.WightmanAxiom MeasureTheory

private theorem reverse_word {P : Set RealTest} (u : List (Letter P)) :
    reverseAdjoint (word u) = word u.reverse := by
  have h (f : RealTest) : JointField.conjugate (JointField.complexify f) =
      JointField.complexify f := SchwartzMap.ext fun _ => Complex.conj_ofReal _
  simp only [reverseAdjoint, word, ← List.map_reverse, List.map_map, Function.comp_def,
    adjointLetter, letter, h]
  rfl

private theorem read_word {P : Set RealTest} (W : JointDistribution 2 (Fin 2))
    (u : List (Letter P)) :
    moment W (word u) =
      W u.length (fun i => (u.get i).1)
        (SchwartzMap.productTensor (fun i => JointField.complexify (u.get i).2.val)) := by
  have h : word u =
      make (fun i : Fin u.length => (u.get i).1)
        (fun i : Fin u.length => JointField.complexify (u.get i).2.val) := by
    simpa only [word, make, List.map_ofFn, letter, Function.comp_def] using
      (congrArg (List.map (letter (P := P))) (List.ofFn_get u)).symm
  rw [h, moment_make]

theorem growth_of_bound {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} (hm : Reconstructs Q M W)
    (hb : ∀ B : ℝ, 1 ≤ B → ∃ D > (0:ℝ), ∀ (n : ℕ), 0 < n →
      ∀ (l : Fin n → Fin 2) (f : Fin n → RealTest),
        (∀ i, HasCompactSupport ⇑(f i)) →
        (∀ i j, (∫ x, ‖Gevrey.timeJet j (f i) x‖) ≤ B^(j+1) * (j.factorial : ℝ)^(5/4:ℝ)) →
        ∀ g : Test 2 n, (∀ X, g X = ((∏ i, f i (X i) : ℝ) : ℂ)) →
          ‖W n l g‖ ≤ D^n * (n.factorial : ℝ)^(15/16:ℝ)) :
    Entire.Growth W (Gevrey.windows (5/4)) := by
  intro F hF
  have each (p : Letter (Gevrey.windows (5/4))) :
      ∃ C > (0:ℝ), ∀ j : ℕ,
        (∫ x, ‖Gevrey.timeJet j p.2.val x‖) ≤ C^(j+1) * (j.factorial : ℝ)^(5/4:ℝ) :=
    p.2.property.2
  choose C hC hj using each
  obtain ⟨K, hK⟩ := (hF.image C).bddAbove
  let B := max 1 K
  have hB : 1 ≤ B := le_max_left _ _
  have hjet (p : Letter (Gevrey.windows (5/4))) (hp : p ∈ F) (j : ℕ) :
      (∫ x, ‖Gevrey.timeJet j p.2.val x‖) ≤ B^(j+1) * (j.factorial : ℝ)^(5/4:ℝ) := by
    have hpB : C p ≤ B := (hK (Set.mem_image_of_mem C hp)).trans (le_max_right _ _)
    exact (hj p j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hC p).le hpB _) (by positivity))
  obtain ⟨D, hD, hbound⟩ := hb B hB
  refine ⟨D*(2:ℝ)^(15/16:ℝ), 15/16, by positivity, by norm_num, by norm_num, ?_⟩
  intro u hu
  by_cases he : u = []
  · subst u
    have hnil : moment W [] = 1 := by
      let v : Vacuum.Word 2 (Fin 2) := []
      refine (hm.2.2.2.1.normalized (labels v) (SchwartzMap.productTensor (tests v))).trans ?_
      rw [SchwartzMap.productTensor_apply]
      simp
    simp [word, pairing, reverseAdjoint, hnil]
  have hu0 : 0 < u.length := List.length_pos_iff.mpr he
  let v := u.reverse ++ u
  let l (i : Fin v.length) := (v.get i).1
  let f (i : Fin v.length) : RealTest := (v.get i).2.val
  let g : Test 2 v.length := SchwartzMap.productTensor (fun i => JointField.complexify (f i))
  have hv : 0 < v.length := by simp [v]; omega
  have hmem (i : Fin v.length) : v.get i ∈ F := by
    apply hu
    simpa only [v, List.mem_append, List.mem_reverse, or_self] using List.get_mem v i
  have hg (X : Config 2 v.length) : g X = ((∏ i, f i (X i) : ℝ) : ℂ) := by
    simp only [g, SchwartzMap.productTensor_apply, Complex.ofReal_prod, JointField.complexify,
      SchwartzMap.postcompCLM_apply]
    rfl
  have hpair : pairing W (word u) (word u) = W v.length l g := by
    rw [pairing, reverse_word]
    simp only [word, ← List.map_append]
    exact read_word W v
  have hread := hbound _ hv l f (fun i => (v.get i).2.property.1)
    (fun i j => hjet (v.get i) (hmem i) j) g hg
  have hsquare : (Real.sqrt ‖pairing W (word u) (word u)‖)^2 ≤
      D^(2*u.length) * ((2*u.length).factorial:ℝ)^(15/16:ℝ) := by
    rw [Real.sq_sqrt (norm_nonneg _), hpair]
    simpa only [v, List.length_append, List.length_reverse, two_mul] using hread
  exact (Real.sqrt_le_sqrt (Complex.re_le_norm _)).trans
    (word_bound_of_sq hD.le (by norm_num) hsquare)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
