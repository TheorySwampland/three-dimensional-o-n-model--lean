module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Angular

/-! Lift the coefficients of the two-copy inequality at a
fixed smearing width. Each radius can use its own finite set of sites.
The quadratic coefficient retains the simultaneous pair of opposite
charge assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
open scoped Topology

open Stress.Insertion.Radial
open QFTInfra.CFT
open Expansion (Lift Admissible Tangential)
open scoped InnerProductSpace

structure Table where
  size : ℕ
  word : Fin size → Word
  weight : Fin size → ℝ

namespace Table
variable (B A : Table) (ν : Collision.State) (v : Word → ℝ)

def read := ∑ j, B.weight j * v (B.word j)

def first := ∑ j, B.weight j * Compute.first (corr ν) (B.word j) A.word A.weight v

def second := ∑ j, B.weight j * Compute.second (corr ν) (B.word j) A.word A.weight v

def Positive := ∀ j, 0 ≤ B.weight j

theorem evaluated (hB : B.Positive) (hν : Length.Return.Active ν) (hv : Angular ν v)
    (t : ℝ) : 0 ≤ B.read v + 2*t * B.first A ν v + t^2 * B.second A ν v :=
  hv.mixture hν B.word A.word A.weight hB t

end Table

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {x y w : Space G Δ} {ν : ℕ → Collision.State} {v : ℕ → Word → ℝ}

structure Experiment (ν : ℕ → Collision.State) (v : ℕ → Word → ℝ) : Prop where
  active : ∀ᶠ i in atTop, Length.Return.Active (ν i)
  source : ∀ᶠ i in atTop, Angular (ν i) (v i)

variable {B A : ℕ → ℕ → Table}

def Supported (B : ℕ → ℕ → Table) : Prop := ∀ j, ∀ᶠ i in atTop, (B j i).Positive

theorem Experiment.read (h : Experiment ν v) (hB : Supported B)
    (hx : Lift f R (fun j i => (B j i).read (v i)) x) : Admissible f R x := by
  apply hx.admissible
  intro j
  filter_upwards [h.active,h.source,hB j] with i hn hv hb
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hv.nonneg hn _)

theorem Experiment.insert (h : Experiment ν v) (hB : Supported B)
    (hx : Lift f R (fun j i => (B j i).read (v i)) x)
    (hy : Lift f R (fun j i => (B j i).first (A j i) (ν i) (v i)) y)
    (hw : Lift f R (fun j i => (B j i).second (A j i) (ν i) (v i)) w) (t : ℝ) :
    Admissible f R (x+(2*t) • y+t^2 • w) := by
  apply ((hx.add (hy.smul (2*t))).add (hw.smul (t^2))).admissible
  intro j
  filter_upwards [h.active,h.source,hB j] with i hn hv hb
  exact (B j i).evaluated _ _ _ hb hn hv t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
