module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

/-! A bounded approximation is enough for strong compactness on every
refining ultrafilter. Earlier concentric resampling does not change the
prediction on the later sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r B d : ℝ}

open StatisticalMechanics
open Stress.Fixed.Construction (gibbsAverage_tower)

variable {p : Ultrafilter ℕ} {Δ : ℝ}

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : (p : Filter ℕ) ≤ atTop) (hs : Scales Q Δ) (hX : Approximation ν u p X) :
    ∃ v : Magnetic Q, v ∈ Outer.space Q (1/4) ∧ StrongOn hS f hu p
      (fun i => predicted ν (width 1 (u i)) (X i)) v := by
  obtain ⟨c,hc,G,hg⟩ := hX _ zero_lt_one
  have hb : ∀ᶠ i in p, ‖vector ν (X i)‖ ≤ 1+c := by
    filter_upwards [hg] with i hi
    refine (norm_le_norm_sub_add _ (c • vector ν (G i))).trans (add_le_add hi.2.2 ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_of_le_one_right hc.le (vector_unit hi.1)
  obtain ⟨w,_,hw⟩ := weak hS hl hk (by positivity) hb
  exact ⟨_,Outer.predict_mem _ _,prediction hν hS hf ht hl hk hs hX hw⟩

theorem nested {t R : ℝ} (hr : t ≤ R) (F : Bond.Observable) :
    predicted ν R ⟨_,continuous_resample betaChi (ball t) F⟩ = predicted ν R F := by
  have hb : IsBoundedObservable F := .of_continuous F.continuous
  have ht := gibbsAverage_tower (ball_mono hr) hb
  have hs (Λ : Finset Site) (G : Bond.Observable) :
      gibbsAverage Λ G = resample betaChi Λ G := by
    funext σ
    simp only [gibbsAverage,integral_updateLaw]
  let G : Bond.Observable := ⟨_,continuous_resample betaChi (ball t) F⟩
  rw [hs (ball R) F,hs (ball t) F] at ht
  have he : gibbsAverage (ball R) G = resample betaChi (ball R) F := ht
  rw [hs] at he
  unfold predicted
  exact congrArg (vector ν) (ContinuousMap.ext fun σ => congrFun he σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
