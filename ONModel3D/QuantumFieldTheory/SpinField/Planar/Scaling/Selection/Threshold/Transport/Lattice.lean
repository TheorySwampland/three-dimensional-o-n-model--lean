module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
import NonzeroQFT.SelectionSupport

/-! Finite magnetic windows on the original grid. Every evaluation
uses the same spacing and probe unit, including repeated or overlapping
supports. The limit is taken only along realizations of a cluster law. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Collision (State UnitFn)
open Collision.Split.Translation (Sample)
open Collision.Spot.Average (Picks score sites)
open Stress.Fixed.Construction.Magnetic (moment_sample)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_box_of_hasCompactSupport)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}

def Synchronized (ν : State) (S : LatticeFamily) (p : RealTest)
    (G : Spacing → ℝ) (g : ↥(clusterLaws ν S p) → ℝ) : Prop :=
  ∀ (Q : ↥(clusterLaws ν S p)) (a : ℕ → Spacing), Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q.val) →
    Tendsto (fun j => G (a j)) atTop (𝓝 (g Q))

theorem Synchronized.continuous {G : Spacing → ℝ} {g : ↥(clusterLaws ν S p) → ℝ}
    (h : Synchronized ν S p G g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : Continuous g := by
  classical
  let f (μ : FieldLaw 2) := if h : μ ∈ clusterLaws ν S p then g ⟨μ,h⟩ else 0
  have he (Q : ↥(clusterLaws ν S p)) : f Q.val = g Q := dite_eq_left Q.property
  have hc := Equator.Orbit.continuousOn_of_moving hν hS hp
    (F := fun _ => f) (fun _ => G) (by
      intro a u r μ ha ht _
      let Q : ↥(clusterLaws ν S p) := ⟨μ,a,ha,ht⟩
      change Tendsto (fun j => G (a j)) atTop (𝓝 (f Q.val))
      rw [he Q]
      exact h Q a ha ht)
  have hq : Continuous (fun Q : ↥(clusterLaws ν S p) => f Q.val) :=
    hc.comp_continuous ((continuous_const (y := Speed.spacing 0)).prodMk continuous_subtypeVal)
      (fun Q => ⟨Set.mem_univ _,Q.property⟩)
  exact hq.congr he

/-- Real magnetic monomial with independent compact test functions. -/
structure Monomial where
  n : ℕ
  l : Fin n → Fin 2
  f : Fin n → RealTest
  compact : ∀ i, HasCompactSupport ⇑(f i)

namespace Monomial

def eval (v : Monomial) (μ : FieldLaw 2) : ℝ :=
  mixedMoment μ (fun i => componentTest (v.l i) (v.f i))

theorem sample_exists (v : Monomial) (a : Spacing) (i : Fin v.n) :
    ∃ s : Finset Site, Sample a (v.f i) s := by
  obtain ⟨R,hR⟩ := exists_box_of_hasCompactSupport a.property (v.compact i)
  exact ⟨box R,hR⟩

def sample (v : Monomial) (a : Spacing) (i : Fin v.n) : Finset Site :=
  (v.sample_exists a i).choose

def grid (v : Monomial) (ν : State) (z : UnitFn) (a : Spacing) : ℝ :=
  ∑ u : Picks (v.sample a), score a v.f u * ((z a).val ^ v.n * spinMoment ν v.l (sites u))

theorem grid_eq (v : Monomial) (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing) :
    v.grid ν z a = v.eval (law ν S z a) :=
  (moment_sample ν hS z v.l (f := v.f) (s := v.sample a)
    (fun i => (v.sample_exists a i).choose_spec)).symm

theorem sync (v : Monomial) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    Synchronized ν S p (v.grid ν (probeUnit ν S p)) (fun Q => v.eval Q.val) := by
  intro Q a ha ht
  simp_rw [grid_eq v ν hS]
  exact ((probe_limit_of_tendsto hν hS hp ha ht).2 v.n
    (fun i => componentTest (v.l i) (v.f i))).2.2

end Monomial

/-- A finite signed sum can accommodate different orders in a single
readout. Coefficients and test functions are independent of the mesh. -/
structure Row where
  count : ℕ
  weight : Fin count → ℝ
  word : Fin count → Monomial

namespace Row

def eval (d : Row) (μ : FieldLaw 2) : ℝ :=
  ∑ i, d.weight i * (d.word i).eval μ

def grid (d : Row) (ν : State) (z : UnitFn) (a : Spacing) : ℝ :=
  ∑ i, d.weight i * (d.word i).grid ν z a

theorem grid_eq (d : Row) (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing) :
    d.grid ν z a = d.eval (law ν S z a) := by
  simp only [grid,eval,fun v => Monomial.grid_eq v ν hS]

theorem sync (d : Row) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    Synchronized ν S p (d.grid ν (probeUnit ν S p)) (fun Q => d.eval Q.val) := by
  intro Q a ha ht
  exact tendsto_finsetSum _ fun i _ => ((d.word i).sync hν hS hp Q a ha ht).const_mul _

theorem continuous (d : Row) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    Continuous (fun Q : ↥(clusterLaws ν S p) => d.eval Q.val) :=
  (d.sync hν hS hp).continuous hν hS hp

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
