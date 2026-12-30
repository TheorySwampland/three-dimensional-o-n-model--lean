module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel

/-! The analytic limit is intrinsic to the chosen physical filter.
A failed derivative limit would produce a second analytic selection
with the same dense measurements and a different derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Stress.Fixed.Gap.Compact (pointLimit)

variable {m : ℕ} {u : Ultrafilter ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ}
    {G : Config 2 m → ℝ}

structure Reads (u : Ultrafilter ℕ) (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (G : Config 2 m → ℝ) : Prop where
  analytic : ∀ {y}, Function.Injective y → AnalyticAt ℝ G y
  jet : ∀ (I : List (Fin m × Fin 3)) {x : ℕ → Fin m → Site} {y : Config 2 m},
    Function.Injective y → Tendsto (fun j => Stress.position (a j) ∘ x j) u (𝓝 y) →
      Tendsto (fun j => differences (a j) I (F j) (x j)) u (𝓝 (derivatives I G y))

theorem Reads.moving (h : Reads u a F G) {x : ℕ → Fin m → Site} {y : Config 2 m}
    (hy : Function.Injective y) (hx : Tendsto (fun j => Stress.position (a j) ∘ x j) u (𝓝 y)) :
    Tendsto (fun j => F j (x j)) u (𝓝 (G y)) :=
  h.jet [] hy hx

theorem Selectable.reads (h : Selectable u a F) : ∃ G, Reads u a F G := by
  obtain ⟨k, _, hk⟩ := h.branch (R := fun _ _ => True) fun _ => .of_forall fun _ => trivial
  let G := pointLimit (a ∘ k) (F ∘ k)
  refine ⟨G, fun {_} hy => hk.analytic hy, ?_⟩
  intro I x y hy hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra hn
  have hb := (not_eventually.mp hn).eventually
  have hs (n : ℕ) := (Metric.tendsto_nhds.mp hx _ (fraction_mem n).1).and hb
  obtain ⟨j, hj, ha⟩ := h.branch hs
  have hp : Tendsto (fun n => Stress.position (a (j n)) ∘ x (j n)) atTop (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [fraction_limit.eventually_lt_const hd] with n hh
    exact (hj n).1.trans hh
  have hm := ha.onDense.differences ha.charts ha.scale tendsto_id I (x ∘ j) y hy hp
  have hd : derivatives I (pointLimit (a ∘ j) (F ∘ j)) y = derivatives I G y :=
    derivatives_eq_on_injective (fun _ ht => ha.agree hk ht) I hy
  rw [one_mul, hd] at hm
  obtain ⟨n, hn'⟩ := (Metric.tendsto_nhds.mp hm _ he).exists
  exact (hj n).2 hn'

variable {N : ℕ → ℕ} {X : ℕ → Fin m → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Walls.reads (h : Walls u N X) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) :
    ∃ G, Reads u (mesh ∘ N) (product ν X) G :=
  (h.selectable hν ht hn).reads


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
