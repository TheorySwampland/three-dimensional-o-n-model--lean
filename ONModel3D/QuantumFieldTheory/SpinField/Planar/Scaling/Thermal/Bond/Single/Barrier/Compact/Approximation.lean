module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Record
import ONModel3D.StatisticalMechanics.FiniteVolume

/-! The needed tail condition is uniform approximation in second moment
by bounded local observations. This form also permits a moving cutoff index. -/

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

def Approximation (ν : Bond.State) (u : ℕ → ℕ) (l : Filter ℕ) (X : ℕ → Bond.Observable) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∃ G : ℕ → Bond.Observable, ∀ᶠ i in l,
    Gap.Report.Test (G i) 1 ∧ DependsOn (G i) (inner (u i) : Set Site) ∧
    ‖vector ν (X i) - c • vector ν (G i)‖ ≤ d

theorem vector_unit {F : Bond.Observable} (h : Gap.Report.Test F 1) :
    ‖vector ν F‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq,vector,ContinuousMap.inner_toLp,one_pow]
  simp only [starRingEnd_apply,star_trivial]
  exact (le_abs_self _).trans (((h.mul h).mean ν.toMeasure).trans_eq (one_mul _))

theorem vector_smul (ν : Bond.State) (c : ℝ) (F : Bond.Observable) :
    vector ν (c • F) = c • vector ν F :=
  map_smul (ContinuousMap.toLp 2 ν.toMeasure ℝ) c F

theorem predicted_smul (ν : Bond.State) (R c : ℝ) (F : Bond.Observable) :
    predicted ν R (c • F) = c • predicted ν R F := by
  unfold predicted
  rw [← vector_smul]
  apply congrArg (vector ν)
  apply ContinuousMap.ext
  intro σ
  change resample betaChi (ball R) (c • F) σ = c * resample betaChi (ball R) F σ
  unfold resample
  rw [← integral_volumeLaw,← integral_volumeLaw]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]

variable {x y : ℕ → Vector ν} {v : Magnetic Q} {c : ℝ}

theorem tested [l.NeBot]
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : l ≤ atTop) (hx : Weak hS f hu l x v) (hy : Weak hS f hu l y w)
    (hc : 0 < c) (hδ : ∀ᶠ i in l, ‖x i - c • y i‖ ≤ d)
    (h : Tested v r B) : Tested w r ((B+d)/c) := by
  intro Y hY
  have ht := ((hy Y).const_mul c).sub (hx Y)
  have hz := (((tendsto_read_sq ν hS f hl Y).sqrt).mono_left hk).const_mul d
  simp only [Real.sqrt_sq (norm_nonneg _)] at hz
  have he : c * ⟪w,probe Q Y⟫_ℝ - ⟪v,probe Q Y⟫_ℝ ≤ d * ‖probe Q Y‖ := by
    refine le_of_tendsto_of_tendsto ht hz ?_
    filter_upwards [hδ] with i hi
    rw [norm_sub_rev] at hi
    let Z := read ν hS f (reciprocal (u i) (hu i)) Y
    have hm := (real_inner_le_norm (c • y i - x i) Z).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    rw [inner_sub_left,real_inner_smul_left] at hm
    exact hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,add_mul]
  linarith only [he,h Y hY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
