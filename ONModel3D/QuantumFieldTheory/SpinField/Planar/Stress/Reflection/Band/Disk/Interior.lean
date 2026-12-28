module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Sweep

/-!
# Resampling a set of interior spins

The two regions can overlap arbitrarily. Successive refreshes only
use the coordinates present in both regions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

open Function

variable {Ω A : Finset Site}

def refill (I : Finset Site) (u : Pattern 2 Ω) (v : Pattern 2 A) : Pattern 2 Ω :=
  fun x => if h : x.val ∈ A then (if x.val ∈ I then v ⟨x.val,h⟩ else u x) else u x

theorem continuous_refill (I : Finset Site) (u : Pattern 2 Ω) :
    Continuous (refill (A := A) I u) := by
  refine continuous_pi fun x => ?_
  unfold refill
  split
  · split
    · exact continuous_apply _
    · exact continuous_const
  · exact continuous_const

private theorem refill_insert (I : Finset Site) {x : Site} (hx : x ∈ Ω) (ha : x ∈ A)
    (u : Pattern 2 Ω) (v : Pattern 2 A) (η : Spin 2) :
    refill (insert x I) u (update v ⟨x,ha⟩ η) = update (refill I u v) ⟨x,hx⟩ η := by
  funext y
  by_cases h : y.val = x
  · have hy : y = ⟨x,hx⟩ := Subtype.ext h
    subst y
    simp [refill, ha]
  have hy : y ≠ ⟨x,hx⟩ := fun e => h (congrArg Subtype.val e)
  rw [update_of_ne hy]
  by_cases hb : y.val ∈ A
  · simp [refill, hb, h]
  · simp [refill, hb]

theorem integral_refill (I : Finset Site) (F : Pattern 2 Ω → ℝ) (hF : Continuous F) :
    (∫ u, F u ∂reference 2 Ω) =
      ∫ u, ∫ v : Pattern 2 A, F (refill I u v) ∂reference 2 A ∂reference 2 Ω := by
  induction I using Finset.induction_on generalizing F with
  | empty =>
    have he (u : Pattern 2 Ω) (v : Pattern 2 A) : refill ∅ u v = u := by
      funext x
      simp [refill]
    simp only [he, integral_const, probReal_univ, one_smul]
  | @insert x I _ ih =>
    by_cases hx : x ∈ Ω ∧ x ∈ A
    · let g (u : Pattern 2 Ω) (η : Spin 2) := F (update u ⟨x,hx.1⟩ η)
      have hc : Continuous (uncurry g) :=
        hF.comp (continuous_fst.update _ continuous_snd)
      have h := continuous_parametric_integral_of_continuous (μ := sphereLaw 2)
        hc isCompact_univ
      simp only [Measure.restrict_univ] at h
      refine (Path.Sweep.resample ⟨x,hx.1⟩ F hF).trans ((ih _ h).trans ?_)
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      rw [Path.Sweep.resample ⟨x,hx.2⟩ (fun v : Pattern 2 A => F (refill (insert x I) u v))
        (hF.comp (continuous_refill _ u))]
      simp only [refill_insert I hx.1 hx.2, g]
    · have he (u : Pattern 2 Ω) (v : Pattern 2 A) :
          refill (insert x I) u v = refill I u v := by
        funext y
        by_cases hy : y.val = x
        · subst x
          have hn : y.val ∉ A := fun h => hx ⟨y.property, h⟩
          simp [refill, hn]
        · simp [refill, hy]
      simpa only [he] using! ih F hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
