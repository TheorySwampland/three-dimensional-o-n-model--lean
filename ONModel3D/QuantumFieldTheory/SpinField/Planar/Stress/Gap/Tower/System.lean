module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Model

/-!
# A linear system of invisible singlet sources

The observable sequence is linear in the label. Radii and degree
constants are allowed to depend on the entire linear combination.
The positive-axis mirror form has no continuity requirement on the
space of labels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open Grading

structure System (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] where
  free : IsFreeBoundaryState betaChi ν
  source : E → PointSource n
  add : ∀ x y, (source (x + y)).X = (source x).X + (source y).X
  smul : ∀ (a : ℝ) x, (source (a • x)).X = a • (source x).X
  degree : ∀ x, ∃ p : ℝ, (source x).Degree p
  singlet : ∀ x, (source x).Singlet
  invisible : ∀ x, (source x).Invisible ν (magneticTests z)
  regular : ∀ x y, Regular ν n (source x).X (source y).X

namespace System

variable (P : System ν z n E)

theorem zero : (P.source 0).X = 0 := by
  simpa only [zero_smul] using P.smul 0 0

def pair (r : ℝ) (x y : E) : ℝ :=
  value ν n (P.source x).X (P.source y).X r

theorem symmetric (r : ℝ) (x y : E) : P.pair r x y = P.pair r y x := by
  have h : test ν n (P.source x).X (P.source y).X r = test ν n (P.source y).X (P.source x).X r :=
    funext fun j => form_comm P.free _ ((P.source x).bounded j) ((P.source y).bounded j)
  rw [pair, pair, value, value, h]

theorem pair_add (r : ℝ) (x y w : E) :
    P.pair r (x + y) w = P.pair r x w + P.pair r y w := by
  by_cases hr : 0 < r
  · refine tendsto_nhds_unique ((P.regular (x+y) w).limit hr)
      ((((P.regular x w).limit hr).add ((P.regular y w).limit hr)).congr fun j => ?_)
    rw [P.add]
    exact (form_add ν _ ((P.source x).bounded j) ((P.source y).bounded j)
      ((P.source w).bounded j)).symm
  simp only [pair, value, ite_eq_right hr, add_zero]

theorem pair_smul (r b : ℝ) (x y : E) : P.pair r (b • x) y = b • P.pair r x y := by
  by_cases hr : 0 < r
  · refine tendsto_nhds_unique ((P.regular (b • x) y).limit hr)
      ((((P.regular x y).limit hr).const_mul b).congr fun j => ?_)
    rw [P.smul]
    exact (form_smul ν _ _ _ b).symm
  simp only [pair, value, ite_eq_right hr, smul_zero]

def plane (r : ℝ) : Form E :=
  LinearMap.mk₂ ℝ (P.pair r) (P.pair_add r) (P.pair_smul r)
    (fun x y w => by rw [P.symmetric, P.pair_add, P.symmetric r y, P.symmetric r w])
    (fun b x y => by rw [P.symmetric, P.pair_smul, P.symmetric r y])

theorem plane_tendsto (hu : 0 < u) (x y : E) :
    Tendsto (test ν n (P.source x).X (P.source y).X u) atTop (𝓝 (P.plane u x y)) :=
  (P.regular x y).limit hu

theorem plane_mirror (hu : 0 < u) (x y : E) :
    Tendsto (fun j => mixed ν ((P.source x).X j) ((reflected (P.source y)).X j)
      0 (twice ⌊u * n j⌋₊)) atTop (𝓝 (P.plane (2*u) x y)) := by
  refine (P.plane_tendsto (by positivity : 0 < 2*u) x y).congr fun j => ?_
  rw [test, show 2*u / 2 = u by ring]
  exact form_mixed ν _ _ _

theorem plane_analytic (x y : E) :
    AnalyticOnNhd ℝ (fun r => P.plane r x y) (Set.Ioi 0) :=
  (P.regular x y).analytic

theorem plane_symm (r : ℝ) (x y : E) : P.plane r x y = P.plane r y x :=
  P.symmetric r x y

end System

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
