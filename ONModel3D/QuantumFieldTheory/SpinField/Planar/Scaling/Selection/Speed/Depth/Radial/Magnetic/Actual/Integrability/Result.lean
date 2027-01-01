module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Absorb

/-! Every local moving coefficient has relative-density moments
of all finite orders, uniformly in the log window and unit input. -/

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


def Moments (l : Filter ℕ) (a : ℕ → ℝ) (z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ n p B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → ∀ N : ℕ, (N:ℝ) ≤ window a s^B →
    ∀ U ⊆ box N, ∀ v : Fin (n+1) → X, (∀ j, ‖v j‖ ≤ 1) →
      (∑ x, entries (z s i) U x * |W i U x s (n+1) v / entries (z s i) U x|^p) ≤
        Real.exp (δ * window a s)

set_option maxHeartbeats 1500000 in
theorem result (hc : Reliable g Z G)
    (ha : Ray.Aligned g (layers Z) b D e G) (hf : Ray.Fits h G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (Weight.actual w J) t R) :
    Moments l α (layers Z) ((Test.tests A).cylinders.words t R) := by
  intro n p B δ hδ
  obtain ⟨d,hd⟩ := moving h hc ha hf hw hJ hl hr hx n
  obtain ⟨c,hc',ha'⟩ := absorb h.positive d p hδ
  filter_upwards [hd (Word.Density.order d p) B c hc',ha'] with s hs hs' i hi N hN U hU v hv
  have hq := positive (h.source.floor s i) h.lower
  have he := estimate hq (hs i hi N hN) hU v hv
  exact (Word.Density.all_moments he (fun x => (hq U x).le) (total _ _)
    (Real.exp_pos _).le (Real.exp_pos _).le).trans hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
