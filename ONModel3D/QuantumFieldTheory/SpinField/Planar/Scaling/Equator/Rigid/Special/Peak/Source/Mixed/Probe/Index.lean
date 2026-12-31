module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Positivity

/-! Shrink a stress template after fixing the magnetic mesh. Reindex
the two limits on one sequence for the separated difference estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

local instance nested (u : Ultrafilter ℕ) : ((atTop : Filter ℕ).curry (u : Filter ℕ)).NeBot := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in (atTop : Filter ℕ).curry (u : Filter ℕ), False := by rw [h]; simp
  exact (eventually_curry_iff.mp he).exists.choose_spec.exists.choose_spec

def filter (u : Ultrafilter ℕ) : Ultrafilter ℕ :=
  (Ultrafilter.of ((atTop : Filter ℕ).curry (u : Filter ℕ))).map Nat.pairEquiv

def step (k : ℕ) := (Nat.pairEquiv.symm k).2

def size (k : ℕ) := fraction (Nat.pairEquiv.symm k).1

theorem along {P : ℝ → ℕ → Prop} (h : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in u, P e i) :
    ∀ᶠ k in filter u, P (size k) (step k) := by
  have hf : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,.of_forall fun n => (fraction_mem n).1⟩
  refine Ultrafilter.mem_map.mpr ?_
  refine (Ultrafilter.of_le ((atTop : Filter ℕ).curry (u : Filter ℕ))) (eventually_curry_iff.mpr ?_)
  filter_upwards [hf.eventually h] with n hn
  filter_upwards [hn] with i hi
  simpa only [size, step, Equiv.symm_apply_apply] using hi

theorem step_limit : Tendsto step (filter u) u :=
  fun _ h => along (P := fun _ i => i ∈ _) (.of_forall fun _ => h)

theorem limit {f : ℝ → ℕ → ℝ} {a : ℝ → ℝ} {b : ℝ}
    (ha : ∀ᶠ e in 𝓝[>] (0:ℝ), Tendsto (f e) u (𝓝 (a e)))
    (hb : Tendsto a (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun k => f (size k) (step k)) (filter u) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε =>
    along (P := fun e i => dist (f e i) b < ε) ?_
  filter_upwards [ha, Metric.tendsto_nhds.mp hb _ hε] with e he he'
  exact (he.dist tendsto_const_nhds).eventually_lt_const he'

def tensor (K : Column g) (i j : Fin 3) (k : ℕ) : Observable :=
  g.read g.cell (scaledTemplate K.Δ (size k) (K.table i j)) (step k)

def list (K : Column g) (X : ℕ → Observable) (v : Fin m → Symbol) (i j : Fin 3)
    (k : ℕ) : Fin (m+1) → Observable :=
  Fin.cons (tensor K i j k) (slots ν t X v (step k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
