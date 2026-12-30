module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin.Passes

/-! Identification of an inner angular marginal. After clipping at
height A, subtract a channel with the same weak magnetic part. Its
pairing with the original density tends to zero. The variational
inequality for clipping forces convergence in mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Collar
open Wall (vacuum Pair)
open Wall.Separation (Window fieldMeasure)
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
    {F : Field 2 →ᵇ ℝ} {P : ι → Pair} {Z : ι → Reading}
    {W : Ultrafilter ι} {R : ι → Set Site}

theorem Passes.inner (hp : Passes h W j D P Z) (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j (W : Filter ι) atTop)
    (hf : Forecast h W j t D R) (hz : ∀ i, Valid (Z i))
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hd : Dominates W D (fun _ => vacuum)
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    InnerDensity h W j t D (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * Z i σ) := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hd _ (half_pos hε)
  let a := (δ/2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a⁻¹ < δ := by simpa [a] using half_lt_self hδ
  let m := fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure
  let c := sourceScale ∘ P
  let U : ι → Reading := fun i σ => unitSource (P i) σ * Z i σ
  have hu (i) : Valid (U i) := (unit_valid (P i)).mul (hz i)
  have hc (i) : 0 ≤ c i := by unfold c Function.comp sourceScale; positivity
  have hs : ∀ᶠ i in (W : Filter ι), Subdensity (m i) (c i) (U i) :=
    hm.mono fun i hi => report_subdensity hi (hz i)
  let X := fun i => clip a (c i) (D i) (U i)
  have hx (i) : Valid (X i) := clip_valid _ ha (hc i) (hu i)
  have hX (i) : DependsOn (X i) (D i) := clip_on ..
  obtain ⟨Y,hw⟩ := hf.channel r hν hS hj hx (.of_forall hX)
  let T := fun i σ => X i σ - Y.read i σ
  have ht (i) : Measurable (T i) := (hx i).1.sub (Y.valid i).1
  have hb (i σ) : |T i σ| ≤ 1 := ((hx i).gap (Y.valid i) |>.2 σ).2
  have ho : ∀ᶠ i in (W : Filter ι), DependsOn (T i) (D i) :=
    Y.support.mono fun i hi _ _ he => congrArg₂ (· - ·) (hX i he) (hi he)
  have h₁ : Tendsto (fun i => c i * (∫ σ, U i σ * T i σ ∂vacuum)) (W : Filter ι) (𝓝 0) := by
    refine (hp T ht hb ho hw).congr' (hm.mono fun i hi => ?_)
    rw [normalized_source hi]
    simp only [U,c,Function.comp_apply,mul_assoc]
  have h₂ := (hw.strong hS ht hb Y.valid Y.magnetic).const_mul a
  let b := ε/2/a
  have h₃ : 0 < b := div_pos (half_pos hε) ha
  have h₄ := h₁.sub h₂
  rw [mul_zero,sub_zero] at h₄
  refine ⟨a,ha,Y,?_⟩
  filter_upwards [hh,hs,Y.support,h₄.eventually_lt_const (mul_pos ha (sq_pos_of_pos h₃))]
    with i hi hs' hY hu'
  have hl := hi (X i) (hx i) (hX i) ((clip_mass (D i) ha hs').trans_lt ha')
  have hv := (clip_difference ha (hc i) (hu i) (Y.valid i) hY).trans_lt hu'
  have he := (sq_lt_sq.mp ((mul_lt_mul_iff_right₀ ha).mp hv)).trans_eq (abs_of_pos h₃)
  have hg : a * loss vacuum (X i) (Y.read i) < ε/2 :=
    (lt_div_iff₀' ha).mp ((le_abs_self _).trans_lt he)
  exact (clip_triangle (D := D i) ha hs' (Y.valid i)).trans_lt
    ((add_lt_add hl hg).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin
end
