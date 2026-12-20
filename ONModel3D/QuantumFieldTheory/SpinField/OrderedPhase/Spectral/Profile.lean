module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Merge

/-! The two-step comparison of Critical.DoubleMerge and Critical.TorusProfile
for a density with the diagonal order property. This version needs no
internal symmetry and can be applied to one centered component. -/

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

open Real Set

variable {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ}

theorem DiagonalOrder.double_merge (ho : DiagonalOrder F) (h : RegularSpectrum ρ F)
    (e : Equiv.Perm (Fin 3)) {t d : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1) :
    F (phaseTriple e t d d) ≤ 4 * F (fun _ => toPhase (t/3)) := by
  let r := t/3
  let s := min (r/2) d
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨by unfold r; linarith [ht.1],by unfold r; linarith [ht.2]⟩
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by linarith [hr'.1]) hd.1,
    (min_le_right _ _).trans hd.2⟩
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith [hr'.1])
  have h3 : r+r+r ≤ 1 := by unfold r; linarith [ht.2]
  have h1 := ho.merge_le_twice h e hr' (by linarith [hr'.1] : r+r ≤ 1) hs'.1 hsr hsr
  have h2 := ho.merge_le_twice h (e * Equiv.swap 1 2) hs'
    (by linarith [hs'.1] : r+r-s+r ≤ 1) hs'.1 (by linarith) hsr
  rw [phaseTriple_const] at h1
  rw [phaseTriple_swap,phaseTriple_swap] at h2
  have hu : r+r-s+r-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hr'.1],by linarith [hs'.1]⟩
  have hl := h.triple_le e ht hd hu hs' (by unfold r; linarith [hs'.1]) (min_le_right _ _)
  change F (phaseTriple e t d d) ≤ 4 * F (fun _ => toPhase r)
  linarith only [h1,h2,hl]

theorem DiagonalOrder.profile (ho : DiagonalOrder F) (h : RegularSpectrum ρ F) :
    TorusProfile F (axisSup F) := by
  have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      4 * F (fun _ => toPhase (t/3)) ∈ upperBounds (axialValues F t) := by
    rintro _ ⟨e,d,hd,rfl⟩
    exact ho.double_merge h e ht hd
  have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : BddAbove (axialValues F t) := ⟨_,hbound t ht⟩
  have hu (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (e : Equiv.Perm (Fin 3))
      (d : ℝ) (hd : d ∈ Ioc (0:ℝ) 1) : F (phaseTriple e t d d) ≤ axisSup F t :=
    le_csSup (hb t ht) ⟨e,d,hd,rfl⟩
  refine ⟨fun t ht => (h.nonneg _).trans (hu t ht 1 t ht),?_,?_,
    fun _ hp t ht => h.axis_upper hp ht (hb t ht),?_⟩
  · intro r hr' t ht hrt
    refine csSup_le (axialValues_nonempty F t) ?_
    rintro _ ⟨e,d,hd,rfl⟩
    exact (h.triple_le e ht hd hr' hd hrt le_rfl).trans (hu r hr' e d hd)
  · intro r hr' t ht hrt
    dsimp only
    rw [mul_comm (r^2)]
    refine (le_div_iff₀ (pow_pos hr'.1 2)).mp (csSup_le (axialValues_nonempty F r) ?_)
    rintro _ ⟨e,d,hd,rfl⟩
    have he := h.compare (phaseTriple_offAxes e hr' hd hd) (phaseTriple_offAxes e ht hd hd)
    rw [phaseTriple_ratio e hr' ht hrt,div_pow] at he
    rw [mul_comm (t^2),mul_div_assoc]
    exact he.trans (mul_le_mul_of_nonneg_right (hu t ht e d hd) (by positivity))
  · intro p hp t ht hle
    have ht' : t/3 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h0 : (fun _ : Fin 3 => toPhase (t/3)) ∈ offAxes := fun _ => toPhase_ne_zero ht'
    refine (csSup_le (axialValues_nonempty F t) (hbound t ht)).trans
      (mul_le_mul_of_nonneg_left (h.antitone h0 hp ?_) (by norm_num))
    intro i
    exact (hle i).trans_eq (angleNorm_small ht').symm

theorem DiagonalOrder.axial_bounded (ho : DiagonalOrder F) (h : RegularSpectrum ρ F)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : BddAbove (axialValues F t) := by
  refine ⟨4 * F (fun _ => toPhase (t/3)),?_⟩
  rintro _ ⟨e,d,hd,rfl⟩
  exact ho.double_merge h e ht hd

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
