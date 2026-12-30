module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Forecast

/-! For any bounded reading on the table there is a channel on the
same table whose difference has zero weak magnetic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window Decision Annulus)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ}
variable {R : ι → Set Site} {W : Ultrafilter ι} {Y : ι → Reading}

theorem weak_of_scores (hS : IsRawField S) (hx : ∀ i, Valid (X i)) (hy : ∀ i, Valid (Y i))
    (hw : ∀ F : Field 2 →ᵇ ℝ, (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun i => ∫ σ, score h F (j i) σ * (X i σ - Y i σ) ∂vacuum) l (𝓝 0)) :
    WeakZero h l j (fun i σ => X i σ - Y i σ) := by
  intro F
  let a := ‖F‖+1
  have ha : 0 < a := by unfold a; positivity
  let f := fun ω => (F ω+a)/(2*a)
  have hb ω : f ω ∈ Set.Icc (0:ℝ) 1 := by
    have hn := abs_le.mp ((F.norm_coe_le_norm ω).trans (le_add_of_nonneg_right zero_le_one) :
      |F ω| ≤ a)
    exact ⟨div_nonneg (by linarith only [hn.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith only [hn.2])⟩
  let Z : Field 2 →ᵇ ℝ := .ofNormedAddCommGroup f
    ((F.continuous.add continuous_const).div_const _) 1
    (fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have hz := hw Z hb
  have hu := hw 1 (fun _ => ⟨zero_le_one,le_rfl⟩)
  have he := (hz.const_mul (2*a)).sub (hu.const_mul a)
  rw [mul_zero,mul_zero,sub_zero] at he
  refine he.congr fun i => ?_
  have hi (G : Field 2 →ᵇ ℝ) (hg : ∀ ω, G ω ∈ Set.Icc (0:ℝ) 1) :
      Integrable (fun σ => score h G (j i) σ * (X i σ - Y i σ)) vacuum := by
    simp_rw [mul_sub]
    have hv := valid h hS hg (j i)
    exact (hv.mul (hx i)).int vacuum |>.sub' ((hv.mul (hy i)).int vacuum)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hi _ hb).const_mul _) ((hi 1 (fun _ => ⟨zero_le_one,le_rfl⟩)).const_mul _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let w := Window.normalized h (j i) σ
  change 2*a*((F w+a)/(2*a)*(X i σ - Y i σ)) - a*(1*(X i σ-Y i σ)) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  change _ = F w * (X i σ-Y i σ)
  ring

private theorem exchange_test {A B C : Reading} {D : Set Site}
    (ha : Valid A) (hb : Valid B) (hc : Valid C) (hs : DependsOn B D) :
    (∫ σ, predictOld D A σ * (B σ - C σ) ∂vacuum) =
      ∫ σ, A σ * (B σ - predictOld D C σ) ∂vacuum := by
  have hp := predictOld_valid D ha
  have hq := predictOld_valid D hc
  simp_rw [mul_sub]
  rw [integral_sub ((hp.mul hb).int _) ((hp.mul hc).int _),
    integral_sub ((ha.mul hb).int _) ((ha.mul hq).int _),inner_predict ha hb hs,
    ← inner_predict ha hq (predictOld_on ..)]
  simp_rw [mul_comm (predictOld D A _)]
  rw [inner_predict hc hp (predictOld_on ..)]

theorem Forecast.project (hr : Forecast h l j t D R)
    (hS : IsRawField S) (hx : ∀ i, Valid (X i)) (hy : ∀ i, Valid (Y i))
    (hs : ∀ᶠ i in l, DependsOn (X i) (D i))
    (hw : WeakZero h l j (fun i σ => X i σ - Y i σ)) :
    WeakZero h l j (fun i σ => X i σ - predictOld (D i) (Y i) σ) := by
  refine weak_of_scores hS hx (fun i => predictOld_valid _ (hy i)) fun F hf => ?_
  have hp (i) := valid h hS hf (j i)
  have he := hw.strong hS (fun i => (hx i).1.sub (hy i).1)
    (fun i σ => ((hx i).gap (hy i) |>.2 σ).2)
    (fun i => predictOld_valid (D i) (hp i)) (hr _ hf)
  exact he.congr' (hs.mono fun i hi => exchange_test (hp i) (hx i) (hy i) hi)

theorem Forecast.channel (hr : Forecast h W j t D R) (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (W : Filter ι) atTop) (hx : ∀ i, Valid (X i))
    (hs : ∀ᶠ i in (W : Filter ι), DependsOn (X i) (D i)) :
    ∃ Z : Channel h W j t D, WeakZero h W j (fun i σ => X i σ - Z.read i σ) := by
  obtain ⟨y,hy⟩ := sample_of_angular h hν hS hj hx
  obtain ⟨Y,hY,he⟩ := sample_of_field r hS hy.1 hy.2.1 hj
  have hp := he.projects r hν hS hj hY hy.1 hy.2.1
  have hm := hr.predicts r hν hS hj hY hy.1 hy.2.1 he
  refine ⟨⟨_,fun i => predictOld_valid (D i) (hY i),.of_forall fun _ => predictOld_on ..,
    fun ε hε => ?_⟩,hr.project hS hx hY hs (hy.difference hp hS hx hY)⟩
  obtain ⟨F,hF⟩ := hm ε hε
  exact ⟨F,hF.mono fun _ hi => ⟨hi.1.mono (Set.subset_univ _),hi.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
