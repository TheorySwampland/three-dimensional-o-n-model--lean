module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Source

/-! Separation on every physical scale, tested by one annulus of a
single charged law and its rescaled magnetic moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
  {d A Δ : ℝ} {j : ι → ℕ} {f : ι → Pair}

/-- The target moment is always read at unit radius, whereas the
lattice window is placed at the specified physical radius. -/
def Fixed (h : Realizes ν S p u Q) (j : ι → ℕ) (f : ι → Pair)
    (l : Filter ι) (M : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ (r : Spacing) (g : Annulus 1) (k : ℕ),
    Integrable (fun ω : Field 2 => (ω g.val)^k) M.toMeasure ∧ Tendsto
      (fun i => ∫ σ, (f i).source σ * value h (j i) (outward r Δ g).val σ ^ k ∂vacuum)
        l (𝓝 (∫ ω, (ω g.val)^k ∂M.toMeasure))

theorem Fixed.measured {h : Realizes ν S p u Q} (hm : Fixed h j f l M Δ)
    (r : Spacing) (g : Annulus r.val) : measured h j f l (M.map (rescale r Δ)) g := by
  intro k
  obtain ⟨hi,ht⟩ := hm r (inward r Δ g) k
  rw [outward_inward] at ht
  have hp : Measurable (fun ω : Field 2 => ω g.val ^ k) :=
    ((continuous_eval_const g.val).pow k).measurable
  have he : (fun ω : Field 2 => ω g.val ^ k) ∘ rescale r Δ =
      fun ω => ω (inward r Δ g).val ^ k := by
    funext ω
    rw [Function.comp_apply, rescale_apply]
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hp.aestronglyMeasurable
    (rescale_measurable ..).aemeasurable, he, integral_map
      (rescale_measurable ..).aemeasurable hp.aestronglyMeasurable]
  simp only [rescale_apply]
  exact ⟨hi,ht⟩

/-- A singular unit-annulus law and its measured moments supply the
characteristic tests at every positive radius. -/
theorem Fixed.magnetic [l.NeBot] {h : Realizes ν S p u Q} (hm : Fixed h j f l M Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds l (u ∘ j) f d A) (hq : Scales Q Δ)
    (hs : (Q.toMeasure.map (read 1)).MutuallySingular (M.toMeasure.map (read 1))) :
    ∀ t > (0 : ℝ), ∃ L : FieldLaw 2,
      (Q.toMeasure.map (read t)).MutuallySingular (L.toMeasure.map (read t)) ∧
      ∀ g : Annulus t, Tendsto
        (fun i => ∫ σ, (f i).source σ • Window.exponential g.val
          (Window.normalized h (j i) σ) ∂vacuum) l
        (𝓝 (∫ ω, Window.exponential g.val ω ∂L.toMeasure)) := by
  intro t ht
  have ha := hb.positive
  obtain ⟨C,hC,hd⟩ := single_eventual ℝ (N := u ∘ j) (P := f) (s := t) hw
    ⟨A^2 * (128 : ℝ)^d,by positivity,collar hb (h.strict.tendsto_atTop.comp hj) ht⟩
  refine ⟨_,rescale_singular hq ⟨t,ht⟩ hs,fun g => ?_⟩
  exact (hm.measured ⟨t,ht⟩ g).exponential hν hS hp ht hj hC.le hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
