module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Choice
import Mathlib.Tactic.Positivity

/-! Track the representative measurements on a fixed countable
dense family of configurations. Any two such selections determine
the same analytic germ throughout the separated region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open TopologicalSpace
open Stress.Fixed.Gap.Compact (atPoint OnDense pointLimit)

variable {m : ℕ} {u : Ultrafilter ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin m → Site) → ℝ}

def selectedValue (u : Ultrafilter ℕ) (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (y : Config 2 m) := limUnder (u : Filter ℕ) (atPoint a F y)

structure Branch (u : Ultrafilter ℕ) (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (k : ℕ → ℕ) : Prop where
  scale : Vanishing (a ∘ k)
  charts : Difference.HasCharts (a ∘ k) (F ∘ k)
  dense : ∀ r, Function.Injective (denseSeq (Config 2 m) r) →
    Tendsto (atPoint (a ∘ k) (F ∘ k) (denseSeq (Config 2 m) r)) atTop
      (𝓝 (selectedValue u a F (denseSeq (Config 2 m) r)))

theorem Selectable.branch (h : Selectable u a F) {R : ℕ → ℕ → Prop} (hr : ∀ n, ∀ᶠ j in u, R n j) :
    ∃ k : ℕ → ℕ, (∀ n, R n (k n)) ∧ Branch u a F k := by
  let y := denseSeq (Config 2 m)
  have hb (n : ℕ) : ∀ᶠ j in u, ∀ r ∈ Finset.range (n+1), Function.Injective (y r) →
      dist (atPoint a F (y r) j) (selectedValue u a F (y r)) < fraction n := by
    refine (eventually_all_finset _).mpr fun r _ => ?_
    by_cases hy : Function.Injective (y r)
    · exact (Metric.tendsto_nhds.mp (h.value hy) _ (fraction_mem n).1).mono fun _ hj _ => hj
    exact .of_forall fun _ hh => (hy hh).elim
  obtain ⟨k, hk, ha, hc⟩ := h _ (fun n => (hr n).and (hb n))
  refine ⟨k, fun n => (hk n).1, ha, hc, ?_⟩
  intro r h'
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop r, fraction_limit.eventually_lt_const he] with n hn hn'
  exact ((hk n).2 r (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h').trans hn'

namespace Branch

variable {i j : ℕ → ℕ} {x : Config 2 m} (h : Branch u a F i)

include h

theorem onDense : OnDense (a ∘ i) (F ∘ i) :=
  fun r hr => (h.dense r hr).cauchySeq

theorem analytic (hx : Function.Injective x) :
    AnalyticAt ℝ (pointLimit (a ∘ i) (F ∘ i)) x :=
  h.onDense.analytic h.charts h.scale hx

theorem agree (h' : Branch u a F j) (hx : Function.Injective x) :
    pointLimit (a ∘ i) (F ∘ i) x = pointLimit (a ∘ j) (F ∘ j) x := by
  by_contra hn
  have he := ((h.analytic hx).continuousAt.sub (h'.analytic hx).continuousAt).eventually_ne
    (sub_ne_zero.mpr hn)
  have hi : ∀ᶠ v in 𝓝 x, Function.Injective v := (isOpen_injective_config m).mem_nhds hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hi.and he)
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (Config 2 m)).exists_mem_open Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨hy, hv⟩ := hsub hk
  exact hv (sub_eq_zero.mpr ((h.dense k hy).limUnder_eq.trans (h'.dense k hy).limUnder_eq.symm))

end Branch


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
