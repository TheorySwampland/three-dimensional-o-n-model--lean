module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Row
import Mathlib.Tactic.Abel

/-! Identify the derivative and the actual corrected column on the full unit ball, along any moving basepoint and at each fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

variable [l.NeBot] [CompleteSpace X] {n k J M : ℕ} {x : ℕ → X} {ξ : X}
    {V : Fields X p.q} {T : Laws A X S}
    (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)

local notation "X₀" => potential p j p.Y
local notation "X₁" => potential p j V
local notation "F₀" => functional p j p.F
local notation "F₁" => functional p j T
local notation "S₀" => fun s : Time => S (j (Prod.fst s))
local notation "Y₀" => fun s : Time => y (Prod.fst s)

variable {B : ℝ}

variable [FiniteDimensional ℝ X]

include b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem unit (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hB : 0 < B) (n k : ℕ) :
    Pick.Accurate (slice l y B) Y₀ (homogeneous p j) S₀ k
      (fun s => potential p j (derivative p p.Y ξ) s n (x s.1) - X₁ s n (x s.1))
      (fun s => functional p j (differential p.F ξ) s n (x s.1) - F₁ s n (x s.1)) := by
  have hx' : ∀ᶠ s in l, ‖((1:ℝ)/2) • x s‖ ≤ 1/2 := by
    filter_upwards [hx] with s hs
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_right (by norm_num) hs
  let r := Classical.choice (Word.Arm.sampling X n)
  have ht := result p b hj hy hr hx' hξ hB n (k+1)
  refine (ht.scale (Residual.scale_slice hy B) ((2:ℝ)^n)).congr ?_ ?_
  · exact .of_forall fun s => Pick.full (Pick.form (p.u n)
      ((p.series.built (j s.1)).forward n (slot p.R j s)))
      (Pick.form r (b.graded (j s.1) n (slot p.R j s)).1) (x s.1) ξ
  exact .of_forall fun s => Pick.full (Pick.form (p.u n)
    ((p.series.built (j s.1)).backward n (slot p.R j s)))
    (Pick.form r (b.graded (j s.1) n (slot p.R j s)).2) (x s.1) ξ

theorem corrected (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hB : 0 < B) (n k : ℕ) :
    Pick.Accurate (slice l y B) Y₀ (homogeneous p j) S₀ k
      (fun s => potential p j (derivative p p.Y ξ) s n (x s.1) -
        potential p j (Center.corrected hκ p.lower p.F V) s n (x s.1))
      (fun s => functional p j (differential p.F ξ) s n (x s.1) - F₁ s n (x s.1)) := by
  have ht := unit p b hj hy hr hx hξ hB n k
  refine (ht.shift (fun s => Center.scalar hκ p.lower p.F V (j s.1) (x s.1)
    n (slot p.R j s))).congr (.of_forall fun s => ?_) (.of_forall fun _ => rfl)
  simp only [potential,Center.corrected_eq,state]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
