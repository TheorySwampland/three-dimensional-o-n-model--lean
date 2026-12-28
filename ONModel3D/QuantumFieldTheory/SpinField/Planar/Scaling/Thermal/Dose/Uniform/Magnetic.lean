module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis

/-! Magnetic windows on the unit annulus can be dilated with a
common asymptotic lattice amplitude. Both limiting cylinder laws
then remain fixed, even when the charged law is specified only at
unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Exclusion (SourceBounds)
open Exclusion.Wall (Pair)
open Exclusion.Wall.Separation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology

variable {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
    {d A Δ e : ℝ} {j : ι → ℕ} {f : ι → Pair}

abbrev Index := Fin 2 × Exclusion.Wall.Separation.Scalar 1

def window (r : Spacing) (Δ : ℝ) : Window r.val Index where
  colour := Prod.fst
  test a := r.val ^ (Δ-3) • Dilation.probe ⟨r.val⁻¹,inv_pos.mpr r.property⟩ a.2.val
  inside a x hx := by
    have hg : a.2.val (r.val⁻¹ • x) ≠ 0 := by
      intro he
      apply hx
      change r.val ^ (Δ-3) * a.2.val (r.val⁻¹ • x) = 0
      rw [he,mul_zero]
    have hp := a.2.property _ hg
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r.property),← div_eq_inv_mul,
      le_div_iff₀ r.property,div_le_iff₀ r.property] at hp
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

theorem observe (r : Spacing) (Δ : ℝ) :
    (window r Δ).observe ∘ Annulus.rescale r Δ = (Annulus.all 1).observe := by
  funext ω a
  have he : componentTest (N := 2) a.1 ((window r Δ).test a) =
      (Annulus.outward r Δ (Annulus.component a)).val := by
    apply SchwartzMap.ext
    intro x
    change (r.val ^ (Δ-3) * a.2.val (r.val⁻¹ • x)) • EuclideanSpace.single a.1 (1:ℝ) =
      r.val ^ (Δ-3) • (a.2.val (r.val⁻¹ • x) • EuclideanSpace.single a.1 (1:ℝ))
    rw [mul_smul]
  change (Annulus.rescale r Δ ω) (componentTest a.1 ((window r Δ).test a)) =
    ω (Annulus.component a).val
  rw [he,Annulus.rescale_apply,Annulus.inward_outward]

theorem observe_law (Q : FieldLaw 2) (r : Spacing) (Δ : ℝ) :
    (Q.map (Annulus.rescale r Δ)).map (window r Δ).observe = Q.map (Annulus.all 1).observe := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (window r Δ).measurable (Annulus.rescale_measurable ..),observe]

private theorem amplitude {a t : ℝ} (ht : 0 < t) :
    t^3 * Real.sqrt (2 * (t^(-2*Δ) / a^2)) * t^(Δ-3) = Real.sqrt (2 / a^2) := by
  rw [show 2 * (t^(-2*Δ) / a^2) = t^(-2*Δ) * (2/a^2) by ring,
    Real.sqrt_mul (Real.rpow_nonneg ht.le _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le,← mul_assoc,mul_right_comm _ _ (t^(Δ-3)),
    ← Real.rpow_natCast,← Real.rpow_add ht,← Real.rpow_add ht]
  rw [Nat.cast_ofNat,show (3:ℝ) + -2 * Δ * (1/2) + (Δ-3) = 0 by ring,Real.rpow_zero,one_mul]

theorem coefficient (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hd : Bond.Detected Q Δ e) :
    ∃ C : ℝ, ∀ r : Spacing, ∀ᶠ i in atTop,
      |Window.coefficient h r.val i * r.val^(Δ-3)| ≤ C := by
  obtain ⟨_,_,⟨R⟩,_⟩ := hd
  refine ⟨|Real.sqrt (2 / R.unit.val^2)| + 1,fun r => ?_⟩
  have ht := ((Window.coefficient_limit h hν hS hp r.property).mul_const (r.val^(Δ-3))).abs
  rw [R.line r.property,amplitude r.property] at ht
  exact ht.eventually_le_const (lt_add_one _)

/-- The charged characteristic functions are read on the given
realization. After each fixed dilation their limiting law is the
same on the unit annulus. -/
def Covariant (h : Realizes ν S p u Q) (j : ι → ℕ) (f : ι → Pair)
    (l : Filter ι) (M : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ (r : Spacing) (g : Annulus r.val),
    Tendsto (fun i => ∫ σ, (f i).source σ • Window.exponential g.val
      (Window.normalized h (j i) σ) ∂Exclusion.Wall.vacuum) l
      (𝓝 (∫ ω, Window.exponential g.val ω ∂(M.map (Annulus.rescale r Δ)).toMeasure))

theorem Covariant.family {h : Realizes ν S p u Q} (hm : Covariant h j f l M Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hq : Scales Q Δ) (hd : Bond.Detected Q Δ e)
    (hs : (Q.toMeasure.map (Annulus.read 1)).MutuallySingular
      (M.toMeasure.map (Annulus.read 1))) :
    Nonempty (Family l (u ∘ j) f Index) := by
  have hl (r : Spacing) :
      Q.map (window r Δ).observe = Q.map (Annulus.all 1).observe := by
    simpa only [Annulus.rescale_law hq] using observe_law Q r Δ
  have hsing (r : Spacing) :
      (Q.toMeasure.map (window r Δ).observe).MutuallySingular
        ((M.map (Annulus.rescale r Δ)).toMeasure.map (window r Δ).observe) := by
    change (Q.map (window r Δ).observe).toMeasure.MutuallySingular
      ((M.map (Annulus.rescale r Δ)).map (window r Δ).observe).toMeasure
    rw [hl,observe_law]
    exact (Annulus.singular_iff Q M).mp hs
  let R (r : Spacing) := (window r Δ).of_field h hν hS hp r.property hj
    (M.map (Annulus.rescale r Δ)) (hsing r) (fun g hg => hm r ⟨g,hg⟩)
  refine ⟨⟨R,fun r => (hl r).trans (hl _).symm,
    fun r => (observe_law M r Δ).trans (observe_law M _ Δ).symm,?_⟩⟩
  intro a
  obtain ⟨C,hC⟩ := coefficient h hν hS hp hd
  refine ⟨C * (SchwartzMap.seminorm ℝ 0 0) a.2.val,fun r => ?_⟩
  filter_upwards [hj.eventually (hC r)] with i hi x
  let y := ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint (Window.mesh h (j i)).val x
  change |Window.coefficient h r.val (j i) *
    (r.val^(Δ-3) * a.2.val (r.val⁻¹ • y))| ≤ _
  rw [← mul_assoc,abs_mul]
  exact mul_le_mul hi (SchwartzMap.norm_le_seminorm ℝ a.2.val _)
    (abs_nonneg _) ((abs_nonneg _).trans hi)

theorem of_fixed [l.NeBot] {h : Realizes ν S p u Q} (hm : Annulus.Fixed h j f l M Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) f d A) : Covariant h j f l M Δ := by
  intro r g
  have ha := hb.positive
  obtain ⟨C,hC,hcut⟩ := single_eventual ℝ (N := u ∘ j) (P := f) (s := r.val) hw
    ⟨A^2 * (128 : ℝ)^d,by positivity,collar hb (h.strict.tendsto_atTop.comp hj) r.property⟩
  exact (hm.measured r g).exponential hν hS hp r.property hj hC.le hcut

theorem family [l.NeBot] {h : Realizes ν S p u Q} (hm : Annulus.Fixed h j f l M Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) f d A) (hq : Scales Q Δ) (hd : Bond.Detected Q Δ e)
    (hs : (Q.toMeasure.map (Annulus.read 1)).MutuallySingular
      (M.toMeasure.map (Annulus.read 1))) :
    Nonempty (Family l (u ∘ j) f Index) :=
  (of_fixed hm hν hS hp hj hw hb).family hν hS hp hj hq hd hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
