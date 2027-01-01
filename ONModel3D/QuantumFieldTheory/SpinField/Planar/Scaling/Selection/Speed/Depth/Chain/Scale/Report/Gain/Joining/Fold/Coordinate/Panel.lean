module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.CenterLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous identification of the unnormalized word series
and the reparametrized physical row, on the whole retained window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open PowerSeries WordJet
open Marginal
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N s : ℕ} {D : Detector A X} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Chain.Scale.Report (layers)
variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι]
    {l g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {S : ℕ → ℕ}
    {κ : ℝ} {p : ℕ → ℤ → Letters A} {u : Letters A}
    {b : Module.Basis ι ℝ X} {e : Letter.Pattern A → MvPowerSeries ι ℝ}
    {G : ∀ i, ℕ → X → Reverse.Row A (S i)}
    {d : ℕ} {K : Channel d A}
    (h : Linked l w m K u κ D p (layers Z))

local notation "Q" => Test.samples h.lower h.source.floor

open Meet.Weight (actual)
variable {a : ℕ → ℝ}

open Recovery.Letter (Word)
variable {q : ℕ → ℕ → Letters A} {κ' : ℝ} {hκ : 0 < κ'}
    {hq : ∀ s j, Lower (q s j) κ'} {R₀ : ℕ → ℕ} {F : Jet.Laws A X S}

local notation "t₀" => Row.base Q (Row.rows w J (measured_rows (Jet.row R₀ F))) (D.pull K)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem real (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R)
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0) (hp : PositiveScale l a)
    (k B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      i.natAbs ≤ actual w J s → (i+1).natAbs ≤ actual w J s →
      let v := move i s
      ∀ {N}, ∀ hn : N ≤ S v, ∀ x : X, ∀ z : Word A N,
        Grade.linked k
          (PowerSeries.mk fun d => (Test.tests A).cylinders.words t₀ R i (box N) z s d (fun _ => x),
            fun τ => Advance.panel_read hκ hq F v
              (curve k (Window.direction R (fun _ => i) s) x τ) (R₀ v) hn
              (fun y => PowerSeries.C ((Pi.single z 1 : Word A N → ℝ) y))) := by
  filter_upwards [physical h ha hw hJ hl hr hx hp k B,middle hw hJ hl hm hp B]
    with s h₁ h₂ i hi hi₀ hi₁ v N hn x z
  have he := h₁ _ hi hi₀ hi₁ hn (Pi.single z 1) x
  have hy := h₂ _ hi hi₀
  simp only [reading_single,center_law _ hκ hq hy] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
