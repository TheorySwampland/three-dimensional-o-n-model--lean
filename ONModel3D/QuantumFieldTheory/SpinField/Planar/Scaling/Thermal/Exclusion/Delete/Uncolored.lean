module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Borel

/-! The reverse comparison for a one-colour record on the original
lattice. Restoring the two removed regions costs one constant uniform
in both radii. The table, the visible coordinate and all signs of
components missing the rim are kept in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Gap
open Bond (Sample)
open XY.Current (internalBonds mem_internal)
open scoped Topology

namespace Uncolored

open Single (likelihood continuous_likelihood likelihood_depends)
open Stress.Fixed.Construction.WallGate (PinBound)
open Stress.Fixed.Construction.WallGate.Angle (UniformCross)

variable {A : Finset Site} {t L : ℕ} {i : Fin 2} {E : Set Sample} {C : ℝ}

theorem local_event (h : Uncolored A i E) : Bond.Local (A : Set Site) E := by
  refine ⟨h.measurable,fun ω ξ hx he => h.agree ω ξ ?_ ?_ ?_ ?_⟩
  · funext j f
    obtain ⟨hu,hv⟩ := mem_internal.mp f.property
    exact he j f.val hu hv
  · intro x hm j _
    rw [hx x hm]
  · intro x hm
    rw [hx x hm]
  · intro x hm _
    rw [hx x hm]

theorem continuous_bound (ht : 1 ≤ t) (hL : 64 * t ≤ L) (hA : A ⊆ sites t L)
    (ha : A.Nonempty) (hc : ∀ Ω, UniformCross Ω A (ends Ω t L) C)
    (i : Fin 2) (w : Arm.BondState A) (F : SpinConfiguration 2 → ℝ)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (A : Set Site)) :
    (∫ σ, likelihood (fun _ => betaChi) w σ * F (fold w i σ)
      ∂(punctured t (4 * L)).toMeasure) ≤
      Real.exp (2 * C) ^ 2 * ∫ σ, likelihood (fun _ => betaChi) w σ *
        F (fold w i σ) ∂Wall.vacuum := by
  let J : LatticeBond → ℝ := fun _ => betaChi
  let G (σ : SpinConfiguration 2) := likelihood J w σ * F (fold w i σ)
  have hs := hA.trans (sites_subset _ _)
  have hG : Continuous G := (continuous_likelihood J w).mul (hf.comp (continuous_fold w i))
  have hg : DependsOn G (volume t L : Set Site) := by
    intro σ τ he
    have he' : ∀ x ∈ A, σ x = τ x := fun x hx => he _ (hs hx)
    exact congrArg₂ (· * ·) (likelihood_depends J w he') (fold_depends hd w i he')
  have hr (f : LatticeBond) (hm : f ∈ internalBonds A) : retained t L f = J f :=
    ite_eq_left (XY.Current.internal_mono hs hm)
  refine ge_of_tendsto ((tendsto_mean hG).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (volume t L)] with Ω ho
  have hpin := Single.pin (end_disjoint ht hA Ω) (hc Ω) (retained_nonneg t L) (retained_le t L)
  refine (mean_retained ho hG hg).symm.trans_le ?_
  exact average_le (hs.trans ho) ha (fun _ => betaChi_pos.le) hr
    (separates ht hL hA Ω) (Real.exp_pos _).le hpin hf hp hd w i

theorem empty (h : Uncolored ∅ i E) : E = ∅ ∨ E = Set.univ := by
  rcases E.eq_empty_or_nonempty with he | ⟨ω,hw⟩
  · exact Or.inl he
  · refine Or.inr (Set.eq_univ_of_forall fun ξ => (h.agree ω ξ ?_ ?_ ?_ ?_).mp hw)
    · funext j f
      exact (Finset.notMem_empty _ (mem_internal.mp f.property).1).elim
    · simp
    · simp
    · simp

end Uncolored

/-- The punctured free law versus the original vacuum for all records
that forget the chosen colour on components touching the boundary. -/
theorem return_bound (htw : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ}, 1 ≤ t → 64 * t ≤ L → ∀ {A : Finset Site},
      A ⊆ box L \ box (8 * t) → ∀ {i : Fin 2} {E : Set Sample}, Uncolored A i E →
        (Bond.law (fun _ => betaChi) (punctured t (4 * L))).toMeasure.real E ≤
          C * (Bond.law (fun _ => betaChi) (XY.freeState betaChi)).toMeasure.real E := by
  obtain ⟨C,hC,h⟩ := Uncolored.response htw
  refine ⟨Real.exp (2 * C) ^ 2,by positivity,?_⟩
  intro t L ht hL A hA i E he
  rcases A.eq_empty_or_nonempty with rfl | ha
  · rcases he.empty with rfl | rfl
    · simp
    · rw [probReal_univ,probReal_univ,mul_one]
      exact one_le_pow₀ (Real.one_le_exp (by positivity))
  exact he.of_continuous (Uncolored.continuous_bound ht hL hA ha (h ht hL hA) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
