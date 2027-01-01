module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Variation

/-! Arbitrary precision and fixed loss for the actual local
word coefficients on a moving cube. -/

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

local notation "α" => size D p (layers Z) w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D.pull K)


def Control (l : Filter ℕ) (a : ℕ → ℝ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, ∀ j B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → ∀ N : ℕ, (N:ℝ) ≤ window a s^B →
    ∀ f : Reverse.Test A N, Allowed (z s i) j d f →
      ‖coefficient W n s i N f‖ ≤ Real.exp (δ * window a s)

set_option maxHeartbeats 1500000 in
theorem moving (hc : Reliable g Z G)
    (ha : Ray.Aligned g (layers Z) b D e G) (hf : Ray.Fits h G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) :
    Control l α (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n
  have hp : Ray.priced g Z G := by simpa only [layers,move,add_zero,Int.toNat_natCast] using ha.priced
  obtain ⟨d,hd⟩ := restore (directions X) hp hc (n+1)
  have hn := Row.interior hw hJ hl h.positive h.length
  refine ⟨d,fun j B δ hδ => select h.positive (layers Z) j d ?_ B⟩
  intro i L hL f htest
  let v := fun s => move (i.val s) s
  have hs : ∀ᶠ s in l, L s ≤ S (v s) := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := hf i 2
    exact in_panel h.positive hL (hh.mono fun _ hh => hh.1)
  have he : ∀ᶠ s in l, Allowed (Z (v s)) j d (f s) := htest
  have hb := substitute h.positive (hd j) (Ray.shift hw hJ hl h i) hL hs he
    (mild hr.growth h.positive i) hδ
  filter_upwards [hb,column hx hr h.positive hn i,hn.inside h.positive i] with s hb hc hi
  rw [coeff_eq,hc,Row.rows,Row.index,ite_eq_left hi]
  rw [functional,Green.observe,← Orbit.observe_comp] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
