module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Localize

/-! For an orthogonal pair of neutral readings, positivity of all
annular insertions detects the pointwise determinant on the interior
of each window. -/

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

open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Double (wedge both determinant)

namespace Profile

variable (r : Profile K Δ) (hu : Δ ≤ 3/4) {x y : Magnetic K Δ}

def Positive (s : ℝ) (x y : Magnetic K Δ) :=
  ∀ (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ), tsupport κ ⊆ interior W.site →
    ∀ t, 0 ≤ ⟪wedge (vacuum K Δ) x,r.insertion hu W hκ t (wedge (vacuum K Δ) y)⟫_ℝ

theorem detect (hs : UnitRadius s)
    (hx : ⟪x,vacuum K Δ⟫_ℝ = 0) (hy : ⟪x,flow (magneticExtension K) Δ s y⟫_ℝ = 0)
    (hp : r.Positive hu s x y) (W : Window s) {p : Location} (h : p ∈ interior W.site) :
    determinant (vacuum K Δ) x y (r.point s p) = 0 := by
  have hc : ContinuousOn (fun q => determinant (vacuum K Δ) x y (r.point s q)) W.site :=
    ((continuousOn_const.inner (𝕜 := ℝ) (r.point_on W y)).mul
      (continuousOn_const.inner (𝕜 := ℝ) (r.point_on W (vacuum K Δ)))).sub
      ((continuousOn_const.inner (𝕜 := ℝ) (r.point_on W (vacuum K Δ))).mul
        (continuousOn_const.inner (𝕜 := ℝ) (r.point_on W y)))
  refine localize (μ := volume) (f := fun q => determinant (vacuum K Δ) x y (r.point s q))
    W.site_compact h hc ?_
  intro κ hκ hκ'
  exact Double.test_zero (D := flow (magneticExtension K) Δ s)
    (A := r.point s) (f := κ) (r.first_integral W hκ)
    (V := (r.second_integral hu W hκ).total) (hp W hκ hκ')
    (flow_vacuum r.geometry hs) hx hy

theorem detect_inside (hs : 0 < s) (hs' : s ≤ 1/4)
    (hx : ⟪x,vacuum K Δ⟫_ℝ = 0) (hy : ⟪x,flow (magneticExtension K) Δ s y⟫_ℝ = 0)
    (hp : r.Positive hu s x y) {p : Location} (he : p.1 ≠ p.2)
    (h₁ : 2*s < radius p.1) (h₂ : radius p.1 < 1/2)
    (h₃ : 2*s < radius p.2) (h₄ : radius p.2 < 1/2) :
    determinant (vacuum K Δ) x y (r.point s p) = 0 := by
  obtain ⟨W,hW⟩ := surround hs hs' he h₁ h₂ h₃ h₄
  exact r.detect hu ⟨hs,hs'.trans (by norm_num)⟩ hx hy hp W hW

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
