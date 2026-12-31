module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Detection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Truncate

/-! Fourth moments are used only on an inner update, before the
outer projection. Thus no pointwise bound on the normalized unprojected
source has to be uniform in the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable width Magnetic)
open Bond.Single (vector predicted Germ)
open Bond.Single.Barrier (inner)
open Bond.Single.Barrier.Compact (Approximation StrongOn predicted_smul compact germ)
open Bond.Single.Barrier.Compact.Variable (stage stage_source source)
open Bond.Single.History.Moment (DX)
open Uniqueness.Rank.Radial.Wall.Read.Sharp (index)
open Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp (signal)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ K M Δ : ℝ}

open Bond.Single.Barrier.Compact in
theorem of_fourth {l : Filter ℕ}
    (hs : ∀ᶠ i in l, DependsOn (X i) (inner (u i) : Set Site))
    (hm : ∀ᶠ i in l, (∫ σ, |X i σ|^4 ∂ν.toMeasure) ≤ K) :
    Approximation ν u l X := by
  intro d hd
  let A := (Real.sqrt |K| + 1)/d
  have hA : 0 < A := by unfold A; positivity
  have hk : K ≤ d^2*A^2 := by
    rw [← mul_pow,show d*A = Real.sqrt |K| + 1 by unfold A; field_simp]
    exact (le_abs_self _).trans ((Real.sq_sqrt (abs_nonneg K)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2))
  refine ⟨A,hA,fun i => unitClip A (X i),?_⟩
  filter_upwards [hs,hm] with i hi hw
  refine ⟨unitClip_test hA _,?_,le_of_sq_le_sq ?_ hd.le⟩
  · intro σ τ he
    exact congrArg (fun z => Planar.Stress.Fixed.Construction.Trim.clip A z / A) (hi he)
  exact (unitClip_error hA _ ν).trans ((div_le_iff₀ (sq_pos_of_pos hA)).mpr (hw.trans hk))

theorem Input.stage (ha : Input ν p u r X ρ M) :
    Approximation ν u p (fun i => stage ν (u i) (X i)) := by
  let t : Spacing := ⟨1,one_pos⟩
  have hi (n : ℕ) : index t n = n := by simp [index,t]
  have hm := ha.approximate (t := t) le_rfl
  simp only [signal,hi] at hm
  exact hm

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hs : Scales Q Δ) (ha : Input ν p u r X ρ M) :
    ∃ v : Magnetic Q, Germ 1 v ∧ ‖v‖ = 1 ∧ StrongOn hS f h.pos p
      (fun i => source ν (u i) (X i)) v := by
  obtain ⟨v,_,hv⟩ := compact hν hS hf h.strict.tendsto_atTop h.limit.1 hk hs ha.stage
  have hg := germ hν hS hf h hk hs ha.stage hv
  simp only [stage_source] at hv
  refine ⟨v,hg,tendsto_nhds_unique (hv.norm h.limit.1 hk) ?_,hv⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha.norm_pos] with i hi
  rw [source,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)]
  exact (inv_mul_cancel₀ hi.ne').symm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
