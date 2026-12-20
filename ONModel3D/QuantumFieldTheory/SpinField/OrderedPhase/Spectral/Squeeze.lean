module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Profile

/-! Keep the second lift as a bounded additive error on the unit
frequency window. After two merges the full sum of absolute angles,
rather than three times the largest angle, controls the lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

open Set Real

variable {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}
  {a b c d : ℝ}

theorem one_le_alias_angle (e : Equiv.Perm (Fin 3)) (ha : a ∈ Ioc (0:ℝ) 1)
    (b c : ℝ) : 1 ≤ angleNorm (aliasFrequency e (phaseTriple e a b c) (e 0)) := by
  have ht := norm_sub_le (toPhase a + halfTurn) (toPhase a)
  rw [add_sub_cancel_left] at ht
  have hp : angleNorm halfTurn ≤ angleNorm (toPhase a + halfTurn) + angleNorm (toPhase a) := by
    unfold angleNorm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [angleNorm_halfTurn,angleNorm_small ha] at hp
  have hl : 1 ≤ angleNorm (toPhase a + halfTurn) := by linarith [two_le_pi,ha.2]
  simpa [aliasFrequency,diagonalOffset,phaseTriple] using hl

theorem DiagonalOrder.merge_add (ho : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) (hc : c ∈ Ioc (0:ℝ) 1)
    (hab : a+b ≤ 1) (hd : 0 < d) (ha : d < a) (hb : d < b) :
    F (phaseTriple e (a+b-d) d c) ≤ F (phaseTriple e a b c) + axisSup F 1 := by
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨hd.trans ha,by linarith⟩
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨hd.trans hb,by linarith⟩
  exact (ho.merge hr e hc hab hd ha hb).trans (add_le_add_right
    ((ho.profile hr).upper _ (phaseTriple_alias_offAxes e ha' hb' hc) 1
      ⟨zero_lt_one,le_rfl⟩ ⟨e 0,one_le_alias_angle e ha' b c⟩) _)

theorem DiagonalOrder.merge_three (ho : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a+b+c ≤ 1) (hd : d ∈ Ioc (0:ℝ) 1) :
    F (phaseTriple e (a+b+c) d d) ≤ F (phaseTriple e a b c) + 2 * axisSup F 1 := by
  let s := min d (min a (min b c) / 2)
  have hs : 0 < s := lt_min hd.1 (half_pos (lt_min ha (lt_min hb hc)))
  have hsa : s < a := (min_le_right _ _).trans_lt
    ((half_lt_self (lt_min ha (lt_min hb hc))).trans_le (min_le_left _ _))
  have hsb : s < b := (min_le_right _ _).trans_lt
    ((half_lt_self (lt_min ha (lt_min hb hc))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hsc : s < c := (min_le_right _ _).trans_lt
    ((half_lt_self (lt_min ha (lt_min hb hc))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs,(min_le_left _ _).trans hd.2⟩
  have h₁ := ho.merge_add hr e (show c ∈ Ioc (0:ℝ) 1 from ⟨hc,by linarith⟩)
    (by linarith : a+b ≤ 1) hs hsa hsb
  have h₂ := ho.merge_add hr (e * Equiv.swap 1 2) hs'
    (by linarith : a+b-s+c ≤ 1) hs (by linarith) hsc
  rw [phaseTriple_swap,phaseTriple_swap] at h₂
  have h₃ := hr.triple_le e (show a+b+c ∈ Ioc (0:ℝ) 1 from ⟨by linarith,ht⟩)
    hd (show a+b-s+c-s ∈ Ioc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    hs' (by linarith) (min_le_left _ _)
  linarith only [h₁,h₂,h₃]

def totalAngle (p : FrequencyTorus) : ℝ := ∑ i, angleNorm (p i)

theorem DiagonalOrder.lower (ho : DiagonalOrder F) (hr : RegularSpectrum ρ F)
    {p : FrequencyTorus} (hp : p ∈ offAxes) (ht : totalAngle p ≤ 1) :
    axisSup F (totalAngle p) - 2 * axisSup F 1 ≤ F p := by
  rw [sub_le_iff_le_add]
  apply csSup_le (axialValues_nonempty _ _)
  rintro _ ⟨e,d,hd,rfl⟩
  let a (i : Fin 3) := angleNorm (p (e i))
  have he : totalAngle p = a 0 + a 1 + a 2 := by
    unfold totalAngle a
    rw [← Equiv.sum_comp e,Fin.sum_univ_three]
  have ha (i) : a i ∈ Ioc (0:ℝ) 1 :=
    ⟨angleNorm_pos (hp _),(Finset.single_le_sum
      (f := fun j => angleNorm (p j)) (fun j _ => angleNorm_nonneg _) (Finset.mem_univ (e i))).trans ht⟩
  rw [he] at ht ⊢
  refine (ho.merge_three hr e (ha 0).1 (ha 1).1 (ha 2).1 ht hd).trans
    (add_le_add_left (hr.antitone (phaseTriple_offAxes e (ha 0) (ha 1) (ha 2)) hp ?_) _)
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  fin_cases i <;> simp [phaseTriple,angleNorm_small (ha _),a]

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
