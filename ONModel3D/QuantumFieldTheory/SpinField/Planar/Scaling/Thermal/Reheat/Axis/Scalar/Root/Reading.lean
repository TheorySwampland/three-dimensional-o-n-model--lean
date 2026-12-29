module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! The local tensor is read at the origin. All external magnetic
points are specified relative to this origin, in the magnetic unit
of the same row. This convention is used for every translated test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

abbrev Table := Fin 3 → Fin 3 → Ω → ℝ

def entry (b : Length.Band) (z : Spacing) (W : Ω → ℝ) {n : ℕ}
    (l : Fin n → Fin 2) (w : Fin n → Site) : ℝ :=
  z.val^n * ∫ σ, W σ * (∏ k, (σ (w k)).val (l k)) ∂(XY.freeState b).toMeasure

def relative {n : ℕ} (y : Config 2 n) (x : Point 2) : Config 2 n := fun k => y k - x

def Reads (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Table) (F : Entries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ i j, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ k in atTop, ∀ w : Fin n → Site, dist (position (a k) ∘ w) (relative y x) < δ →
        dist (entry (b k) (z k) (X k i j) l w) (F n l y i j x) ≤ ε

/-- Only a single fixed physical box and its ordinary Gibbs
projection enter the local measurement. -/
structure Samples (b : ℕ → Length.Band) (a z : ℕ → Spacing)
    (X : ℕ → Table) (F : Entries) (D : ℝ) : Prop where
  reads : Reads b a z X F
  tests : ∀ᶠ k in atTop, ∀ i j, ScalarTest (box (innerRadius (a k) 1)) (X k i j)
  trace : ∀ᶠ k in atTop, ∀ σ, ∑ i, X k i i σ = 0
  prediction : ∀ᶠ k in atTop, ∀ i j,
    (∫ σ, (project (b k) (box (innerRadius (a k) 1)) (X k i j) σ)^2
      ∂(XY.freeState (b k)).toMeasure) ≤ D^2

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Table}
    {F : Entries} {n : ℕ} {x : Point 2} {y : Config 2 n}

theorem Reads.limit (h : Reads b a z X F) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x y)) (i j : Fin 3) {w : ℕ → Fin n → Site}
    (hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 (relative y x))) :
    Tendsto (fun k => entry (b k) (z k) (X k i j) l (w k)) atTop (𝓝 (F n l y i j x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := h l y x hi i j _ (half_pos hε)
  filter_upwards [he,Metric.tendsto_nhds.mp hw δ hδ] with k hk hkw
  exact (hk _ hkw).trans_lt (half_lt_self hε)

theorem Reads.translates (h : Reads b a z X F) (ha : Vanishing a) (i j : Fin 3) :
    Sphere.Translates (fun m l y x => F m l y i j x) := by
  intro m l y x hi u
  let Y := fun k => y k + u
  have ht : Function.Injective (Fin.cons (x+u) Y) := by
    have he : Fin.cons (x+u) Y = (fun t : Point 2 => t + u) ∘ Fin.cons x y := by
      funext p
      cases p using Fin.cases <;> rfl
    rw [he]
    exact fun _ _ he => hi (add_right_cancel he)
  have he : relative Y (x+u) = relative y x := by
    funext k
    exact add_sub_add_right_eq_sub _ _ _
  let w := fun k => Collision.cell (a k) ∘ relative y x
  have hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 (relative y x)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  exact tendsto_nhds_unique (h.limit l ht i j (w := w) (by rw [he]; exact hw))
    (h.limit l hi i j hw)

theorem Reads.regular (h : Reads b a z X F) (ha : Vanishing a) : Motion.Regular F := by
  intro m l y x hi i j
  let v : Config 2 m × Point 2 → Config 2 m := fun p => relative p.1 p.2
  have hv : Continuous v := continuous_pi fun k =>
    ((continuous_apply k).comp continuous_fst).sub continuous_snd
  have ht : Continuous (fun p : Config 2 m × Point 2 => (Fin.cons p.2 p.1 : Config 2 (m+1))) := by
    refine continuous_pi (Fin.cases ?_ fun k => ?_)
    · exact continuous_snd
    exact (continuous_apply k).comp continuous_fst
  have hin : ∀ᶠ p : Config 2 m × Point 2 in 𝓝 (y,x), Function.Injective (Fin.cons p.2 p.1) :=
    ((Stress.Fixed.Construction.isOpen_injective_config _).preimage ht).eventually_mem hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := h l y x hi i j _ (half_pos hε)
  filter_upwards [hin,Metric.tendsto_nhds.mp (hv.tendsto (y,x)) δ hδ] with p hp hnear
  let w := fun k => Collision.cell (a k) ∘ v p
  have hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 (v p)) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  refine lt_of_le_of_lt (le_of_tendsto
    ((h.limit l hp i j (w := w) hw).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [he,(hw.dist tendsto_const_nhds).eventually_lt_const hnear] with k hk hk'
  exact hk _ hk'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root
end
