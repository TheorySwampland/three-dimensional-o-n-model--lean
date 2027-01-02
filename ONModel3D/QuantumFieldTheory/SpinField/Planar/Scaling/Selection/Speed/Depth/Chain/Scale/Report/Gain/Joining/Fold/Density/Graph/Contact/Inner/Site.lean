module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Measured

/-! The magnetic label at the origin always acts by its original spin. The other letters are allowed to depend on the observation site. This makes the change of units at the fixed center exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner

open Critical Network Network.Flow Finset MeasureTheory
open Flow.Mark (Space Book Leg)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open WordJet (Direction testNorm)
open PowerSeries (C coeff)
open scoped Matrix Classical Topology

variable {κ : Type} (F : Frame κ) (N : Tuning κ) (g : Sphere)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
open TreeJet (Model)
open Reference (Expansion)
open Room (leafAt)

variable {A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X) (site : Point 2 → I)
    (Q : Model (I → A)) (V : Site → Leg → (I → A) → Direction)
    (Z : Site → (I → A) → Direction) (c : Fin 2)

local notation "a₀" => Signal.step F j
local notation "V₀" => letter F mark U s j x site
local notation "P₀" => fun g c => Flow.Mark.word Direction (leafAt F N g c)
local notation "q₀" => fun g => Ratio.physical F mark U s j x (phase F N g) F.long

def evaluate (V : Site → Leg → (I → A) → Direction)
    (Z : Site → (I → A) → Direction) (f : (I → A) → Direction) :
    Space Direction →ₗ[Direction] Site → Direction :=
  LinearMap.pi fun v => (Relay.pairing Q (f * Z v)).comp (Limb.place (V v)).toLinearMap

theorem evaluate_apply (f : (I → A) → Direction) (Y : Space Direction) (v : Site) :
    evaluate Q V Z f Y v = Q.law (Limb.place (V v) Y * (f * Z v)) :=
  congrArg Q.law (mul_comm ..)

theorem evaluate_smul (f : (I → A) → Direction) (r : Direction) (Y : Space Direction) :
    r • evaluate Q V Z f Y = evaluate Q V Z (r • f) Y := by
  funext v
  rw [Pi.smul_apply,evaluate_apply,evaluate_apply,smul_mul_assoc]
  exact (map_smul (Relay.pairing Q (Limb.place (V v) Y)) r (f * Z v)).symm

def sample (g : Sphere) (c : Fin 2) :=
  evaluate Q V Z (Limb.place V₀ (P₀ g c))

def insertion (g : Sphere) (c : Fin 2) : Space Direction →ₗ[Direction] Direction :=
  (cell F N g 0 (a₀)).comp (sample F N mark U s j x site Q V Z g c)

omit [Fintype I] in
theorem translated (hg : ∃ i : ℤ, g.2.val = F.period^i)
    (hp : Flow.Slot.Placement F (1/3)) (n : ℕ)
    (hu : ∀ i < n,
      PowerSeries.constantCoeff (Ratio.weight F mark U s j x (phase F N (F.sink i g)) F.long) ≠ 0) :
    factor F (q₀) g n • Limb.place V₀ (P₀ (F.sink n g) c) =
      Limb.place V₀ (P₀ g c) := by
  induction n with
  | zero => rw [sink_zero,factor,one_smul]
  | succ n ih =>
    have he := point_change F N mark U s j x site hp (F.sink n g)
      (Room.power_bottom hg n) (hu n n.lt_succ_self) c
    rw [sink_add] at he
    rw [factor,mul_smul,he]
    exact ih fun i hi => hu i (by omega)

theorem recover (hg : ∃ i : ℤ, g.2.val = F.period^i)
    (hp : Flow.Slot.Placement F (1/3)) (n : ℕ)
    (hu : ∀ i < n,
      PowerSeries.constantCoeff (Ratio.weight F mark U s j x (phase F N (F.sink i g)) F.long) ≠ 0)
    (Y : Space Direction) :
    factor F (q₀) g n * insertion F N mark U s j x site Q V Z (F.sink n g) c Y =
      cell F N g n (a₀) (sample F N mark U s j x site Q V Z g c Y) := by
  rw [insertion,LinearMap.comp_apply,cell_zero,← smul_eq_mul,← map_smul,sample,evaluate_smul,
    translated F N g mark U s j x site c hg hp n hu]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner
end
