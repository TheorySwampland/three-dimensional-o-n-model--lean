module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Band
import Mathlib.Tactic.Linarith

/-! Linear operations and finite sums of weak integrals require no norm on the output ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical

variable {J E : Type} [CommRing J] [Algebra ℝ J] [CommRing E] [Algebra ℝ E]
    {f g : Vector → J} {w v : J} {s t : Set Vector}

theorem map (h : Total s f v) (A : J →ₗ[ℝ] E) :
    Total s (fun z => A (f z)) (A v) := fun μ => h (μ.comp A)

theorem right (h : Total s f v) (u : J) : Total s (fun z => f z * u) (v*u) :=
  map h (LinearMap.mulRight ℝ u)

theorem left (h : Total s f v) (u : J) : Total s (fun z => u * f z) (u*v) :=
  map h (LinearMap.mulLeft ℝ u)

theorem smul (h : Total s f v) (a : ℝ) : Total s (fun z => a • f z) (a • v) :=
  map h (a • LinearMap.id)

theorem add (h : Total s f v) (k : Total s g w) :
    Total s (fun z => f z + g z) (v+w) := by
  intro μ
  simp only [map_add]
  exact ⟨(h μ).1.add (k μ).1,by rw [integral_add (h μ).1 (k μ).1,(h μ).2,(k μ).2]⟩

theorem sum {ι : Type} (a : Finset ι) {F : ι → Vector → J} {v : ι → J}
    (h : ∀ i ∈ a, Total s (F i) (v i)) :
    Total s (fun z => ∑ i ∈ a, F i z) (∑ i ∈ a, v i) := by
  intro μ
  simp only [map_sum]
  have hh i hi := (h i hi μ).1
  exact ⟨integrable_finsetSum _ hh,by
    rw [integral_finsetSum _ hh]
    exact sum_congr rfl fun i hi => (h i hi μ).2⟩

theorem congr (h : Total s f v) (hs : MeasurableSet s)
    (he : ∀ z ∈ s, f z = g z) : Total s g v := by
  intro μ
  have hc : Set.EqOn (fun z => μ (f z)) (fun z => μ (g z)) s :=
    fun z hz => congrArg μ (he z hz)
  exact ⟨(h μ).1.congr_fun hc hs, (h μ).2.trans (setIntegral_congr_fun hs hc)⟩

theorem recover (hf : Total s f v) (hg : Total s g w) (hs : MeasurableSet s)
    (he : ∀ z ∈ s, f z = g z) : v = w := (congr hf hs he).unique hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
