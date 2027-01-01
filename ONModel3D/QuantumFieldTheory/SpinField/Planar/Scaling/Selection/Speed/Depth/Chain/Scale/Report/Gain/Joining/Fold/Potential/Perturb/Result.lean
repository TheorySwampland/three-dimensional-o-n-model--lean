module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Sample

/-! The solved direction represents the actual derivative at every coefficient, with an arbitrary power error on the same moving time interval. -/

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

def derivative (Y : Fields X p.q) (ξ : X) : Fields X p.q :=
  fun s x n i => slope (n+1) (fun z => Y s z n i) x ξ

def differential (F : Laws A X S) (ξ : X) : Laws A X S :=
  fun s x n i => slope (n+1) (fun z => F s z n i) x ξ

include b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem result (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1)
    (hB : 0 < B) (n k : ℕ) :
    Pick.Accurate (slice l y B) Y₀ (homogeneous p j) S₀ k
      (fun s => potential p j (derivative p p.Y ξ) s n (x s.1) - X₁ s n (x s.1))
      (fun s => functional p j (differential p.F ξ) s n (x s.1) - F₁ s n (x s.1)) := by
  let J := 8*(n+1)+k+6
  let M := Pick.index J n + k+1
  let N := M+4
  have hJ : 8*(n+1) < J := by unfold J; omega
  have hM : 4 ≤ M := by unfold M Pick.index; omega
  have hN : n < N := by unfold N M Pick.index; omega
  have h₀ : N+1 ≤ J*2 := by unfold N M Pick.index J; omega
  exact Pick.recover (P := X₀) (V₀ := X₁) (F := F₀) (T := F₁) (x := fun s => x s.1)
    (ξ := ξ) (Residual.scale_slice hy B) hN hJ (Nat.lt_succ_self (Pick.index J n+k))
    (fun s i _ => Pick.form (p.u i)
      ((p.series.built (j s.1)).forward i (slot p.R j s)))
    (fun s i _ => Pick.form (p.u i)
      ((p.series.built (j s.1)).backward i (slot p.R j s)))
    (node p b hj hy hr hx hξ hM (le_refl N) h₀ hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
