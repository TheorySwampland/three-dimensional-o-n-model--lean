module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Variation

/-! The same moving word coefficients, before evaluation at a
detector increment, are bounded on a local test moment at every
fixed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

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


open Chain.Scale.Report (layers)
open Reverse (normAt)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)

def MomentBound (l : Filter ℕ) (a : ℕ → ℝ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n : ℕ, ∃ M ≥ 2, ∀ B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → ∀ N : ℕ, (N:ℝ) ≤ window a s^B →
    ∀ f : Reverse.Test A N, normAt (z s i) M f ≤ 1 →
      ‖coefficient W n s i N f‖ ≤ Real.exp (δ * window a s)

set_option maxHeartbeats 1500000 in
theorem moment_bound (ha : Ray.Aligned g (layers Z) b D e G) (hf : Ray.Fits h G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) :
    MomentBound l α (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n
  obtain ⟨M,hM,hm⟩ := moments (directions X) ha.priced (n+1)
  have hn := Row.interior hw hJ hl h.positive h.length
  refine ⟨M,hM,fun B δ hδ => uniform_norm h.positive (layers Z) M ?_ B⟩
  intro i L hL f htest
  let j := fun s => move (i.val s) s
  have hs : ∀ᶠ s in l, L s ≤ S (j s) := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := hf i 2
    exact in_panel h.positive hL (hh.mono fun _ hh => hh.1)
  have he : ∀ᶠ s in l, normAt (layers Z (j s) 0) M (f s) ≤ 1 := by
    filter_upwards [htest] with s htest
    rw [layers,show move 0 (j s) = j s by simp [move]]
    exact htest
  have hb := substituted h.positive hm (Ray.shift hw hJ hl h i) hL hs he
    (mild hr.growth h.positive i) hδ
  filter_upwards [hb,column hx hr h.positive hn i,hn.inside h.positive i] with s hb hc hi
  rw [coeff_eq,hc,Row.rows,Row.index,ite_eq_left hi]
  rw [functional,Green.observe,← Orbit.observe_comp] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
