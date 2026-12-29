module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical

/-! First refine the angular discretization of each periodic box, then
increase the box while testing the same fixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Recovery.Plane.Sheet.Mirror (Gate)
open Recovery.Plane.Sheet.Mirror.Block (value value_bound)
open Recovery.Plane.Sheet.Mirror.Time (Bounded)
open scoped Topology BigOperators

local notation "timeShift" => Recovery.Plane.Sheet.Mirror.Time.translate

theorem angular_gate_word_at {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T]
    (F : ∀ n, Angular.Bits n → Spin 2) (β : ℝ) (p : Site →+ T)
    (hF : ∀ n u, Angular.read n (F n u) = u)
    (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    {α : Type*} (S : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) :
    Tendsto (fun n => averageWith F β p n
      (fun u => ∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod p (F n ∘ u)))) atTop
      (𝓝 (∫ η, (∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod p η)) ∂(torusLaw 2 β p).toMeasure)) := by
  classical
  let H (j : α) := timeShift (t j) (value (A j))
  have hH (j : α) : Bounded (H j) := (value_bound (A j)).comp _
  have bH (I : Finset α) : Bounded (fun σ => ∏ j ∈ I, H j σ) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | insert j I hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hH j).mul ih
  obtain ⟨C,hC⟩ := bH S
  exact averageWith_tendsto F β p ht _ (fun _ _ => hC _) (.of_forall (sample_word_tendsto F p hF ht S b x y A t))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
  (p : ∀ i, Site →+ G i) (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))

include hν hp in
theorem angular_gate_word (F : ∀ n, Angular.Bits n → Spin 2)
    (hF : ∀ n u, Angular.read n (F n u) = u)
    (ht : ∀ x, Tendsto (fun n => F n (Angular.read n x)) atTop (𝓝 x))
    {α : Type*} (S : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) :
    Tendsto (fun v : ι × ℕ => averageWith F betaChi (p v.1) v.2
      (fun u => ∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod (p v.1) (F v.2 ∘ u))))
      (l.curry atTop) (𝓝 (∫ σ, (∏ j ∈ S, timeShift (t j) (value (A j)) σ) ∂ν.toMeasure)) := by
  have hg := gate_word hν p hp S b x y A t
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi
  have he := angular_gate_word_at F betaChi (p i) hF ht S b x y A t
  filter_upwards [Metric.tendsto_nhds.mp he _ (half_pos hε)] with n hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hn hi).trans_eq (add_halves ε))

include hν hp in
theorem angular_spin_word {α : Type*} (S : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) :
    Tendsto (fun v : ι × ℕ => Angular.average betaChi (p v.1) v.2
      (fun u => ∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod (p v.1) (Angular.field v.2 u))))
      (l.curry atTop) (𝓝 (∫ σ, (∏ j ∈ S, timeShift (t j) (value (A j)) σ) ∂ν.toMeasure)) := by
  have h := angular_gate_word hν p hp Angular.spin (fun _ => Angular.read_spin) Angular.spin_tendsto S b x y A t
  exact h.congr fun v => averageWith_spin betaChi (p v.1) v.2 _

include hν hp in
theorem angular_canonical_word {α : Type*} (S : Finset α) (b : α → Finset Bit) (x y : ∀ j, Row (b j))
    (A : ∀ j, Gate (x j) (y j)) (t : α → ℤ) :
    Tendsto (fun v : ι × ℕ => averageWith Angular.canonical betaChi (p v.1) v.2
      (fun u => ∏ j ∈ S, timeShift (t j) (value (A j)) (extendPeriod (p v.1) (Angular.canonical v.2 ∘ u))))
      (l.curry atTop) (𝓝 (∫ σ, (∏ j ∈ S, timeShift (t j) (value (A j)) σ) ∂ν.toMeasure)) :=
  angular_gate_word hν p hp Angular.canonical (fun _ => Angular.read_canonical) Angular.canonical_tendsto S b x y A t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
