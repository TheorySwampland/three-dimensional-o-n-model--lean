module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance.Markov

/-! The heated representative reads the original exterior observation
at the shifted height and still belongs to the physical realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Stiffness.Markov (reindex)
open Recovery.Plane (face)

variable {ν : ProbabilityMeasure Config}

theorem shifted (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    (x : Ultra.sections (Plane.family ν)) (happrox : Approximation U t x)
    {s : ℝ} (hs : 0 < s) (p h : ℕ → ℕ) (X : ℕ → Observable)
    (he : ∀ᶠ i in atTop, ∃ hX : IsBoundedObservable (X i),
      DependsOn (X i) (box (p i) : Set Site) ∧
      x.val i = V ν (p i) (X i) hX ∧ h i = p i+2*Plane.count t s i) :
    ∃ u : Ultra.sections (Plane.family ν),
      (∀ᶠ i in atTop, ⇑(u.val i).val =ᵐ[ν.toMeasure]
        fun σ => (ν.toMeasure[X i ∘ reindex (turn (h i)) | face] σ : ℂ)) ∧
      ∃ y, Plane.toWhole hν hW ht y = Ultra.vector U u := by
  let A := Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t s)
  let u := Ultra.act A x
  refine ⟨u,?_ ,?_⟩
  · filter_upwards [he] with i hi
    obtain ⟨hX,hD,hi₀,hi₁⟩ := hi
    have hV : u.val i = V ν (h i) (X i) hX := by
      change (Plane.step hν ^ Plane.count t s i) (x.val i) = _
      rw [hi₀,hi₁]
      exact (advance hν (p i) (X i) hX hD le_rfl (Plane.count t s i)).symm
    rw [hV]
    exact V_ae ν (h i) (X i) hX
  · obtain ⟨y,hy⟩ := heat_of_approx hν hW ht x happrox hs
    refine ⟨y,?_⟩
    change Plane.toWhole hν hW ht y = Ultra.vector U (Ultra.act A x)
    rw [← Ultra.operator_vector]
    exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
