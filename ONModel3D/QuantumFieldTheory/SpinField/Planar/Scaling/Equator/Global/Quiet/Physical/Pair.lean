module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Mesh
import Mathlib.Tactic.Linarith

/-! Both comparisons for separated windows are on the same
refinement. Average over placements after the uniform estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter MeasureTheory Set Real StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Partition (sampleInfo sampleInfo_average)
open Loop.Time
open Loop.Time.Lower (Pairs Enlargement)
open Loop.Time.Lower.Contact (test)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    {V : Filter Light.Index} [V.NeBot] {A B X Y : Set ℂ} {y : ℝ}

theorem lower (hν : IsFreeBoundaryState betaChi ν) (hP : Pairs Ω M t V)
    (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1)
    (ha : IsOpen A) (ha' : Sweep.Window A) (hb : IsOpen B) (hb' : Sweep.Window B)
    (hd : Disjoint (closure A) (closure B)) (hy : y < mutualInfo Ω (M A) (M B)) :
    ∀ᶠ i in U, y ≤ mutualCost (entropy ν) (magnify (exp (t i)) A) (magnify (exp (t i)) B) := by
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  have hh : ∀ᶠ i in U, ∀ w : Circle × ℂ, w.2 ∈ cell →
      y ≤ sampleInfo (entropy ν) (magnify (exp (t i)) A) (magnify (exp (t i)) B) w := by
    apply all_cell
    intro ω hω
    have hi := hP.finite hV ht hΩ ha ha' hb hb' hd
    have he := (hP ω hω ha ha' hb hb' hd).lower
      (Light.Patch.positive _ _) (Light.Patch.normalized _ _) hi hz'
    apply base hV
    filter_upwards [he,(close hν t U ω ha' hb' (hd.mono subset_closure subset_closure)
      (sub_pos.mpr hz)).filter_mono hV] with j hj hh
    change z < Light.Patch.cost (test t ω A) (test t ω B) j at hj
    linarith only [hj,(abs_lt.mp hh).2]
  filter_upwards [hh] with i hi
  obtain ⟨ha₁,ha₂⟩ := sampleInfo_average (Plane.strip hν).empty
    (ha'.magnify (exp_pos (t i))) (hb'.magnify (exp_pos (t i)))
  have h := integral_mono_ae (integrable_const y) ha₁ (ae_mem_cell.mono hi)
  rw [integral_const,probReal_univ,one_smul,ha₂] at h
  exact h

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hP : Pairs Ω M t V)
    (hE : Enlargement Ω M t V) (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : IsOpen X) (hx' : Sweep.Window X) (hy : IsOpen Y) (hy' : Sweep.Window Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y))
    (he : mutualInfo Ω (M X) (M Y) < y) :
    ∀ᶠ i in U, mutualCost (entropy ν) (magnify (exp (t i)) A) (magnify (exp (t i)) B) ≤ y := by
  obtain ⟨z,hz,hz'⟩ := exists_between he
  have hd' := hd.mono (subset_closure.trans (hi.trans subset_closure))
    (subset_closure.trans (hj.trans subset_closure))
  have hh : ∀ᶠ i in U, ∀ w : Circle × ℂ, w.2 ∈ cell →
      sampleInfo (entropy ν) (magnify (exp (t i)) A) (magnify (exp (t i)) B) w ≤ y := by
    apply all_cell
    intro ω hω
    have hf := hE.upper hP hV ht hΩ hω ha hb hx hx' hy hy' hi hj hd hz
    apply base hV
    filter_upwards [hf,(close hν t U ω ha hb hd' (sub_pos.mpr hz')).filter_mono hV]
      with j hk hh
    linarith only [hk,(abs_lt.mp hh).1]
  filter_upwards [hh] with i hi
  obtain ⟨ha₁,ha₂⟩ := sampleInfo_average (Plane.strip hν).empty
    (ha.magnify (exp_pos (t i))) (hb.magnify (exp_pos (t i)))
  have h := integral_mono_ae ha₁ (integrable_const y) (ae_mem_cell.mono hi)
  rw [integral_const,probReal_univ,one_smul,ha₂] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
