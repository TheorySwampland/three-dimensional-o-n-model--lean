module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action

/-!
# Finite contour for the passive stress action

Use twice the cell weights. The factor cancels the half in the central
matrix test, keeping its diagonal entries within the unit bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

def grid (hn : Tendsto n atTop atTop) (hr : 0 < r) (hr' : r < 1/16)
    (hd : ∀ c, (Y (κ c)).Degree 3) (hA : ContinuousOn A unitShell) : Class.Contour n where
  faces := Fintype.card Face
  active i := Y (κ ((Fintype.equivFin Face).symm i))
  cubic _ := hd _
  count j := Fintype.card (Cell r (n j))
  index j i := Fintype.equivFin Face (cell r (n j) i).1
  sites j i := ![0,(cell r (n j) i).2.val,remote (n j)]
  weight j i := 2 * r^(2+1) *
    Flux.weight A r (n j) (cell r (n j) i).1.1 (cell r (n j) i).1.2 (cell r (n j) i).2.val
  mass := by
    have hM := Flux.mass_pos A
    refine ⟨2 * r^(2+1) * Flux.mass A, by positivity, ?_⟩
    filter_upwards [Flux.covers hn hr] with j hj
    simp only [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2),
      abs_of_pos (by positivity : 0 < r^(2+1)), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (sum_cells r (n j) (fun a b x => |Flux.weight A r (n j) a b x|)).trans_le
      (Flux.mass_le hA hj)
  apart := by
    refine ⟨r/128, by positivity, ?_⟩
    filter_upwards [apart hn hr hr'] with j hj i
    exact hj _ (cell r (n j) i).2.property

def triple (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (κ : Face → ι) (y : ι) (j : ℕ) (X : Observable) : Flux.Channels Site :=
  fun a b x => Class.triple ν X ((Y (κ (a,b))).X j) ((Y y).X j) ![0,x,remote (n j)]

theorem scaled (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (κ : Face → ι) (y : ι) (j : ℕ) (X : Observable) (c : ℝ) (a b : Fin 3) (x : Site) :
    triple ν Y κ y j (c • X) a b x = c * triple ν Y κ y j X a b x := by
  simp only [triple, Class.triple, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem integral_half (hn : Tendsto n atTop atTop) (hr : 0 < r) (hr' : r < 1/16)
    (hd : ∀ c, (Y (κ c)).Degree 3) (hA : ContinuousOn A unitShell)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (y : ι)
    (j : ℕ) (X : Observable) :
    (grid hn hr hr' hd hA).integral ν (Y y) j ((1/2:ℝ) • X) =
      Flux.quadrature A 1 r (n j) (triple ν Y κ y j X) := by
  let f (a b : Fin 3) (x : Site) :=
    2 * r^(2+1) * Flux.weight A r (n j) a b x * triple ν Y κ y j ((1/2:ℝ) • X) a b x
  refine Eq.trans ?_ ((sum_cells r (n j) f).trans ?_)
  · simp only [Class.Contour.integral, grid, f, triple, Equiv.symm_apply_apply]
    rfl
  simp only [f, scaled, Flux.quadrature, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
