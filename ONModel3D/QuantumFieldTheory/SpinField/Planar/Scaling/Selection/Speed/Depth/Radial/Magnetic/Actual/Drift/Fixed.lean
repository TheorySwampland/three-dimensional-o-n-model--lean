module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the translation bootstrap to the same actual center and
detector used for the undisplaced comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Residual (view atOffset unitScale unit_positive unit_length unit_power remap)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Word.Arm (Sampling)
open Jet (Solvers Fields Laws)
open Actual.Stream (Offers difference Origin Resource)
open Residual (unit_exact)

variable [l.NeBot] [CompleteSpace X]
    {V : Model Q Δ m A} {ρ : ℝ}
    {u : ∀ t, Sampling X (t+1)}
    {Y : Fields X (fun s => chain Z (a s))} {H : Laws A X S}
    {b : Solvers (fun s => chain Z (a s)) S X}
    (h : Linked l w n V.K V.q κ D P (layers Z))


open Offset
open Residual (slot on_slice)
open NonGaussian
open Real (exp)
open Translate (place)
local notation "τ" => StatisticalMechanics.move


set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem fixed (W : Physical.System ν V g Z D ε L)
    (hc' : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w)
    (hz : ∀ t, Lower (Z t) κ) (hh : ∀ t, Homogeneous (Z t))
    (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m)
    (hκ' : κ ≤ 1) (hr : r.kernel = Meet.Terminal.rule V.interior 0)
    (hK : Chain.Scale.Report.Gain.Carrier.Tier.Respects V.U.letter V.K)
    (hu : Resource ν δ) (hR : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ t < 2*R s, Update.Ring.Step ν V.interior
      (chain Z (a s) t) (chain Z (a s) (t+1)) η)
    (hg' : ∀ d, Integrability.Strong g R (fun s => 2*R s+1) (fun s => chain Z (a s))
      (fun s x i => H s x d i))
    {hν : IsFreeBoundaryState betaChi ν}
    (he : ∀ᶠ s in g, ∀ t < 2*R s, Update.Ring.Step ν V.interior
      (chain Z (a s) t) (chain Z (a s) (t+1))
      (Chain.Scale.Report.Gain.Carrier.Balance.display hν).choose)
    (hs : Jet.Series g R V.U.letter V.interior h.lower
      (q := fun s => chain Z (a s)) (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D W.sites hc'.floor u b ρ Y H)
    (hv : Along l w fun s t => ValidStep ν V.interior r κ δ (layers Z s t) (layers Z s (t+1)))
    (hf : Offers V.U.letter V.K h.lower μ r l w P F)
    (hg : Offers V.U.letter V.K h.lower μ r l w (layers Z) G)
    (hi : Origin l (size D P (layers Z) w n) (layers Z) (difference V.U.letter P (layers Z) F G)) :
    Fixed l (size D P (layers Z) w n) D P (layers Z) (Jet.row R H) := by
  intro i
  let j := fun s => move (i.val s) s
  let y := unitScale (size D P (layers Z) w n)
  obtain ⟨x,hx⟩ := Bridge.direction h i hc' hl hw
  have hroute := Bridge.route h i hc' hl hw hz hh
  have hS : ∀ᶠ s in l, Real.exp (2*R (j s)) ≤ 1+((S ∘ j) s:ℝ) :=
    hx.tends.eventually (hc'.large.mono fun _ h => h.2.2)
  have hd := Stream.collect h i W.sites (S := S ∘ j) (fun s => hc'.floor (j s))
    (fun _ _ => hh _) hκ' hr hK hv hf hg hx.room hS hi
  constructor
  · obtain ⟨_,_,_,_,hu⟩ := hd.edges 1 le_rfl 1 one_pos
    filter_upwards [on_slice.mp hu,hx.scale.large] with s hu hl
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := hu 0 (by simpa using zero_le_one.trans hl)
    simpa only [view,atOffset,add_zero] using
      And.intro h₁.base.homogeneous h₂.base.homogeneous
  intro N
  let d := 64*N+1
  filter_upwards [eventually_ge_atTop (order d+2)] with t ht'
  have hp := Placement.result hx hs hR ht (fun s => h.source.floor s.1 (atOffset i.val s))
    (fun _ => hh _) (show 0 < t by omega)
  obtain ⟨k,hcost⟩ := Inset.iteration W hroute h.floor ho hm hd hu hp
    (by unfold order; omega : 4 ≤ order d) ht'
  obtain ⟨K,hK,h₀⟩ := recover (hν := hν) hs hx hd hcost (by unfold order at ht'; omega) hg' hm hR
    (hc'.large.mono fun _ h => h.2.2) ht he
  intro B
  have hj : -(d:ℝ) < -((64*N:ℕ):ℝ) := neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  filter_upwards [h₀ B _ hj,Placement.identify hx hs t,back h.positive N] with s h₀ h₁ h₂
  intro L j' F' M hM v hv h' h'' f hf'
  have h₃ := h₀ (R (j s)) ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have h₄ := h₃.one hM hv h' h'' (Reverse.normAt_bound _ K zero_le_one hf')
  rw [mul_one] at h₄
  simp only [Placement.row,slot,add_zero,Int.toNat_natCast,view,atOffset] at h₁
  unfold F'
  rw [← h₁]
  exact h₄.trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
