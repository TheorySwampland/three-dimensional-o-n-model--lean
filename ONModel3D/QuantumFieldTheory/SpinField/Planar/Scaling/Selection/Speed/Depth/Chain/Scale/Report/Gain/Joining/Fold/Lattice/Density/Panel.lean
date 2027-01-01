module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole
import Mathlib.Tactic.Positivity

/-! Obtain a polynomial panel exponent before choosing the spatial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z : ℕ → Letters A} (h : Linked l w m K u κ D p (Chain.Scale.Report.layers Z))


open Window
open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


open Meet.Weight (actual)

def Panel (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, ∀ j : ℕ, ∃ D : ℕ, ∀ B : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ N : ℕ, (N:ℝ) ≤ Real.exp (B*window a s) → ∀ f : Reverse.Test A N, Allowed (z s i) j d f →
      ‖coefficient W n s i N f‖ ≤ Real.exp ((D*B+1:ℝ) * window a s)

set_option maxHeartbeats 1500000 in
theorem ratePanel (hc : Reliable g Z G)
    (ha : Ray.Aligned g (layers Z) b D e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t R)
    (hs : J ≤ fun s => (cap S s:ℝ)) {a : ℕ → ℝ}
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (actual w J s:ℝ)) :
    Panel l a (actual w J) (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n
  have hz : Ray.priced g Z G := by simpa only [layers,move,add_zero,Int.toNat_natCast] using ha.priced
  obtain ⟨d,hd⟩ := restore (directions X) hz hc (n+1)
  refine ⟨d,fun j => ?_⟩
  obtain ⟨D',hD⟩ := rate (hd j)
  refine ⟨D',fun B => ?_⟩
  let δ := (D':ℝ)*B+1
  let W := (Test.tests A).cylinders.words t R
  let P (s : ℕ) (i : ℤ) (M : ℕ) (f : Reverse.Test A M) :=
    i.natAbs ≤ actual w J s → (i+1).natAbs ≤ actual w J s →
    ‖coefficient W n s i M f‖ ≤ Real.exp (δ * window a s)
  have hu : ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      ∀ M : ℕ, (M:ℝ) ≤ Real.exp (B*window a s) → ∀ f : Reverse.Test A M,
      Allowed (Z (Row.index w J s i)) j d f → P s i M f := by
    refine broad_select hp (fun s i => Z (Row.index w J s i)) j d B ?_
    intro i L hL f htest
    have hs' := (broad_index hw hJ hs hl hp ho hL).mono fun s hu => hu (i.val s)
    have hb := wide_substitute hp hD (Row.index_limit hw hJ hl i.val) hL hs' htest
      (mild hr.growth hp i)
    filter_upwards [hb,edge hx hr i] with s hb hc hi hi'
    unfold W
    rw [coeff_eq,hc hi hi',Row.rows]
    rw [functional,Green.observe,← Orbit.observe_comp] at hb
    exact undo_price _ _ hb
  filter_upwards [hu] with s hu i hi hj hk M hm f hf
  exact hu i hi M hm f (by rw [Row.index,ite_eq_left hj]; exact hf) hj hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
