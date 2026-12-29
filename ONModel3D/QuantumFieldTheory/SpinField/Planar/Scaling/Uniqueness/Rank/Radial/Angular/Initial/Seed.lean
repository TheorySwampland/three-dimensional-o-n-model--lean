module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Orbit

/-! Neutral words are generators up to a positive scale. Shrinking
an unscaled test around the marked pair recovers the linear term of
a cut while each quadratic test stays in the generating set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label Cut charge)
open Double (wedge)

def roots (K : Kernel 2) (Δ : ℝ) : Set (Copies K Δ) := {v | Root K Δ v}

theorem seeded (g : Geometry K Δ) : Level.Seeded (Double.generated (roots K Δ)) := by
  have hr {v : Copies K Δ} (hv : Root K Δ v) : v ∈ Double.generated (roots K Δ) :=
    (Double.generates (roots K Δ)).inside hv
  constructor
  · intro a ha
    rw [Sheet.value_eq,← Double.bundle_apply,map_smul,Double.bundle_apply]
    exact (Double.generated (roots K Δ)).smul_mem (hr (Root.basic a ha))
      (Finset.prod_nonneg fun i _ => mass_nonneg Δ (a.z i))
  intro n b c
  let a : Sheet := ⟨_,c.rest.q,c.rest.p,c.rest.good⟩
  let y : Location := (c.pair.p 0,c.pair.p 1)
  have he : two y = c.pair.p := by
    funext i
    fin_cases i <;> rfl
  have hy : Good (Fin.append (two y) a.z) := by
    rw [he]
    exact split_good c
  obtain ⟨R,hR⟩ := around a hy
  obtain ⟨κ,hκ,ht,hl⟩ := approximate R.site_compact hR (linear_on g R)
  have hv : linear K Δ a y = wedge (c.pair.read K Δ) (c.mixed K Δ) := by
    rw [linear,he,← mixed g c]
    rfl
  rw [hv] at hl
  refine ⟨fun j => first K Δ R (κ j),fun j => second K Δ R (κ j),hl,?_⟩
  exact fun j t => hr (Root.start c.rest.neutral R ⟨y,interior_subset hR⟩ (hκ j) (ht j) t)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
