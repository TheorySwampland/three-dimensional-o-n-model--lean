module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Physical

/-!
# Magnetic endpoints in the rotation contour

Expand the central lattice stress in the presence of the surrounding
tensor and the exterior insertion. Each pair of magnetic endpoints has
the same color, and the weight retains its true lattice width.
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

open Insertion.Radial (Index color dir)
open Shell.Visitor (sites points labels)
open Construction.ContactGrid (spinWord)

def letters (σ : Fin 2 → ι) (y : ι) (i : Index) : Fin 3 → ι :=
  ![σ (color i),σ (color i),y]

def placement (N : ℕ) (w : ℕ+) (i : Index) : Fin 3 → Site :=
  sites w (0,![remote N]) i

def positions (δ : ℝ) (i : Index) : Config 2 3 :=
  points δ (0,![axis 2]) i

def branch (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (κ : Face → ι) (σ : Fin 2 → ι) (y : ι) (j : ℕ) (w : ℕ+) (i : Index) : Flux.Channels Site :=
  channel ν Y κ (letters σ y i) j (placement (n j) w i)

def coeff (Δ B : ℝ) (q : Face) (t : ℝ) (i : Index) :=
  Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) (Insertion.pair q) i

theorem split_triple (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (κ : Face → ι) (y : ι) (j : ℕ) (w : ℕ+) (q : Face) (Δ B : ℝ) :
    triple ν Y κ y j (physical Δ B z (mesh (n j)) w (Insertion.pair q)) =
      ∑ i : Index, coeff Δ B q (spread (mesh (n j)) w).val i • branch ν Y κ σ y j w i := by
  funext a b x
  let U := (Y (κ (a,b))).X j
  let D := (Y y).X j
  let F : Observable := fun ξ =>
    U (QFTInfra.LatticeMaximalCorrelation.translate x ξ) *
    D (QFTInfra.LatticeMaximalCorrelation.translate (remote (n j)) ξ)
  have hf : IsBoundedObservable F :=
    (((Y (κ (a,b))).bounded j).translate x).mul (((Y y).bounded j).translate _)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ ((Compact.physical_pairing ν z Δ B (mesh (n j)) w (Insertion.pair q)
    ![] 0 ![] hf).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [F, U, D, spinWord, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_assoc, mul_comm]
    rfl
  refine Finset.sum_congr rfl fun i _ =>
    congrArg (coeff Δ B q (spread (mesh (n j)) w).val i * ·) ?_
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [F, U, D, spinWord, labels, sites, letters, placement, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, hσ, PointSource.spin,
    Matrix.cons_val_succ, QFTInfra.LatticeMaximalCorrelation.translate, add_zero]
  ring

theorem quadrature_linear (A : Point 2 → Tensor) (r : ℝ) (N : ℕ) :
    IsLinearMap ℝ (Flux.quadrature A 1 r N) := by
  constructor
  · intro X Y
    simp only [Flux.quadrature, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  intro c X
  simp only [Flux.quadrature, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

theorem integral_split (hn : Tendsto n atTop atTop) (hr : 0 < r) (hr' : r < 1/16)
    (hd : ∀ c, (Y (κ c)).Degree 3) (hA : ContinuousOn A unitShell)
    (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (y : ι) (j : ℕ) (w : ℕ+) (q : Face) (Δ B : ℝ) :
    (grid hn hr hr' hd hA).integral ν (Y y) j (physical Δ B z (mesh (n j)) w (test q)) =
      ∑ i : Index, coeff Δ B q (spread (mesh (n j)) w).val i *
        Flux.quadrature A 1 r (n j) (branch ν Y κ σ y j w i) := by
  rw [test, Visitor.physical_smul, integral_half, split_triple ν hσ]
  let L := (quadrature_linear A r (n j)).mk' _
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul L _ _)

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
