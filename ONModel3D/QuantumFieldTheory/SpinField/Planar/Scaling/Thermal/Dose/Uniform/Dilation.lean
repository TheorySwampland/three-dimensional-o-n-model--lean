module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

/-! One unit-annulus singularity test suffices if the charged
characteristic functions at two fixed radii agree in the limit.
All differences are taken before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Exclusion
open Exclusion.Wall (Pair vacuum)
open Exclusion.Wall.Separation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology

variable {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ} {Q M : FieldLaw 2}
    {d A Δ e : ℝ} {j : ι → ℕ} {f : ι → Pair} {h : Realizes ν S p u Q}

def phase (h : Realizes ν S p u Q) (j : ι → ℕ) (f : ι → Pair) (g : SpinTest 2) (i : ι) : ℂ :=
  ∫ σ, (f i).source σ • Window.exponential g (Window.normalized h (j i) σ) ∂vacuum

def Stable (h : Realizes ν S p u Q) (j : ι → ℕ) (f : ι → Pair) (l : Filter ι) (Δ : ℝ) : Prop :=
  ∀ (r : Spacing) (g : Annulus 1),
    Tendsto (fun i => phase h j f (Annulus.outward r Δ g).val i - phase h j f g.val i)
      l (𝓝 0)

theorem rescaled (M : FieldLaw 2) (Δ : ℝ) (r : Spacing) (g : Annulus r.val) :
    (∫ ω, Window.exponential g.val ω ∂(M.map (Annulus.rescale r Δ)).toMeasure) =
      ∫ ω, Window.exponential (Annulus.inward r Δ g).val ω ∂M.toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (Annulus.rescale_measurable ..).aemeasurable
    (Window.exponential g.val).continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω => congrArg
    (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (Annulus.rescale_apply r Δ ω g))

theorem Stable.covariant (hs : Stable h j f l Δ)
    (hu : ∀ g : Annulus 1, Tendsto (phase h j f g.val) l
      (𝓝 (∫ ω, Window.exponential g.val ω ∂M.toMeasure))) :
    Covariant h j f l M Δ := by
  intro r g
  have he := (hs r (Annulus.inward r Δ g)).add (hu (Annulus.inward r Δ g))
  rw [Annulus.outward_inward,zero_add] at he
  rw [rescaled]
  exact he.congr fun _ => sub_add_cancel _ _

theorem Covariant.magnetic (hc : Covariant h j f l M Δ) (hq : Scales Q Δ)
    (hs : (Q.toMeasure.map (Annulus.read 1)).MutuallySingular
      (M.toMeasure.map (Annulus.read 1))) : Magnetic l j f h :=
  fun t ht => ⟨_,Annulus.rescale_singular hq ⟨t,ht⟩ hs,hc ⟨t,ht⟩⟩

theorem Stable.family (hs : Stable h j f l Δ) (hm : Magnetic l j f h)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hj : Tendsto j l atTop) (hq : Scales Q Δ) (hd : Bond.Detected Q Δ e) :
    Nonempty (Family l (u ∘ j) f Index) := by
  obtain ⟨M,hsing,hh⟩ := hm 1 one_pos
  exact (hs.covariant hh).family hν hS hp hj hq hd hsing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
