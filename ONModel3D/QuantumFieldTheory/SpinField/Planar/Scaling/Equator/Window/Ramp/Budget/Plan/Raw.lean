module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Design
import Mathlib.Tactic.Linarith

/-! A full-lattice trial with no initial white record. The deterministic
panel height is chosen from the averaged magnetic estimate. The only
field-dependent bound used in that choice concerns the fixed region
before sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Filter Finset StatisticalMechanics MeasureTheory
open NonGaussian (betaChi boxSum)
open Stress.Fixed.Construction.Displacement.Report
open scoped ENNReal

variable {ν : Scale.State} {R m : ℕ} {N : ℝ} {c : Site} {J : Finset Site}
    (t : Grid ν R N) (g : Gap c R J)

def tail (C α : ℝ) : Prop :=
  ∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J g.P (t.W g J) σ) 0
    ∂ν.toMeasure) ≤ (C * N^α + 6) * Real.sqrt (ν.toMeasure.real B)

def estimate (hν : IsFreeBoundaryState betaChi ν) (C α : ℝ) : Prop :=
  t.tail g C α →
    t.average (t.U g J) (t.W g J) (g.gain (White.table hν (boxSum ν R))) ≤
      ENNReal.ofReal (C / (N^α)^2 * (1 + Layer.cmi ν J g.P (t.W g J)) / 2)

theorem design (hν : IsFreeBoundaryState betaChi ν) {d : Rate}
    (hw : 1/g.width ≤ N^t.β) (ha : 12*t.β ≤ d.α)
    (T : Finset (Site × Site)) (he : J = T.biUnion Layer.rect)
    (ht : T.card ≤ m) (hl : (m:ℝ)+343 ≤ N)
    (hb : ∃ᶠ Λ in atTop,
      Bridge.Mean ν (t.law (t.U g J)) g.left.band g.right.band
        (fun ω => J ∪ t.A (t.U g J) ω) Λ R (2 / N^(Bridge.exponent d.p 4)))
    (h : t.estimate g hν d.C d.α) :
    Nonempty (Design hν 3 4 2 g d N (t.Ω (t.U g J))) := by
  classical
  let H := White.table hν (boxSum ν R)
  have hn : 2 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) m]
  let z := d.C / (N^d.α)^2 * (1 + Layer.cmi ν J g.P (t.W g J))
  have hz : 0 < z := by
    have hx : 0 ≤ Layer.cmi ν J g.P (t.W g J) := by
      rw [← H.exact_cost]
      exact H.ssa.cmi_nonneg_of_disjoint
        (truth_disjoint (g.middle_inner.mono_right Geometry.region_middle))
    have := d.constant
    unfold z
    positivity
  have hs : ∃ Y : Panel, Y.Fits (t.W g J) (N^d.p) ∧
      (t.tail g d.C d.α →
        (∫ ω, g.gain H Y (t.A (t.U g J) ω) ∂(t.law (t.U g J)).toMeasure) ≤ z) := by
    by_cases hx : t.tail g d.C d.α
    · obtain ⟨Y,hY,hy⟩ := t.select d.degree hn (g.gain H) (fun _ ω =>
        H.ssa.cmi_nonneg_of_disjoint (truth_disjoint
          (g.middle_inner.mono_right ((t.chosen g hw ω).trans Geometry.region_middle))))
        hz (h hx)
      exact ⟨Y,hY,fun _ => hy⟩
    exact ⟨t.panel _ 0,t.fits d.degree hn ⟨le_rfl,zero_le_one⟩,fun he => (hx he).elim⟩
  obtain ⟨Y,hY,hy⟩ := hs
  obtain ⟨h₁,h₂,h₃,_⟩ := t.size.clearance
  refine ⟨⟨t.law (t.U g J),t.W g J,fun _ => Y,t.A (t.U g J),Geometry.region_middle,
    fun _ => hY,t.chosen g hw,⟨_,4*t.β,h₁,h₂,h₃,?_,?_⟩,
    fun _ => measurable_const,fun _ => (Set.to_countable _).measurableSet,
    fun _ => (Set.to_countable _).measurableSet,t.count g T ht hl he,hb,
    fun ht => ⟨Integrable.of_finite,hy ht⟩⟩⟩
  · push_cast
    linarith only [ha]
  intro x hx y hy
  exact le_trans (le_mul_of_one_le_left
    (mul_nonneg h₁.le (Nat.cast_nonneg _)) (by norm_num : (1:ℝ) ≤ 3))
    (t.distance g x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
