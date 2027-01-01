module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Placement.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Collect

/-! Arbitrary-order comparison on every moving panel. The
coefficients are the same stationary series for each comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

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

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem fit (W : Physical.System ν V g Z D ε L)
    (hc' : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w)
    (hz : ∀ t, Lower (Z t) κ) (hh : ∀ t, Homogeneous (Z t))
    (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m)
    (hκ' : κ ≤ 1) (hr : r.kernel = Meet.Terminal.rule V.interior 0)
    (hK : Chain.Scale.Report.Gain.Carrier.Tier.Respects V.U.letter V.K)
    (hu : Resource ν δ) (hR : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ t < 2*R s, Update.Ring.Step ν V.interior
      (chain Z (a s) t) (chain Z (a s) (t+1)) η)
    (hs : Jet.Series g R V.U.letter V.interior h.lower
      (q := fun s => chain Z (a s)) (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D W.sites hc'.floor u b ρ Y H)
    (hv : Along l w fun s t => ValidStep ν V.interior r κ δ (layers Z s t) (layers Z s (t+1)))
    (hf : Offers V.U.letter V.K h.lower μ r l w P F)
    (hg : Offers V.U.letter V.K h.lower μ r l w (layers Z) G)
    (hi : Origin l (size D P (layers Z) w n) (layers Z) (difference V.U.letter P (layers Z) F G)) :
    Ray.Fits h (Jet.row R H) := by
  intro i N
  let j := fun s => move (i.val s) s
  let y := unitScale (size D P (layers Z) w n)
  obtain ⟨x,hx⟩ := direction h i hc' hl hw
  have hroute := route h i hc' hl hw hz hh
  have hS : ∀ᶠ s in l, Real.exp (2*R (j s)) ≤ 1+((S ∘ j) s:ℝ) :=
    hx.tends.eventually (hc'.large.mono fun _ h => h.2.2)
  have hd := Stream.collect h i W.sites (S := S ∘ j) (fun s => hc'.floor (j s))
    (fun _ _ => hh _) hκ' hr hK hv hf hg hx.room hS hi
  let t := 64*N+6
  have hp := Placement.result hx hs hR ht (fun s => h.source.floor s.1 (atOffset i.val s))
    (fun _ => hh _) (show 0 < t by unfold t; omega)
  obtain ⟨k,f,hcost⟩ := Inset.cost W hroute h.floor ho hm hd hu hp
    (by omega : 4 ≤ 64*N+4) (by unfold t; omega)
  refine ⟨t,by unfold t; omega,k,f,1,zero_le_one,?_⟩
  filter_upwards [hcost,Placement.identify hx hs t,Residual.panel hx.scale hx.room hS (64*N),
    hx.scale.pos,hx.scale.zero.eventually_le_const one_pos,h.positive.pos]
    with s hc he hp hz hu ha
  rw [he] at hc
  have hc' := hc.mono (pow_pos hz _).le le_rfl le_rfl
    (pow_le_pow_of_le_one hz.le hu (by omega : 64*N ≤ 64*N+4))
  rw [unit_exact ha] at hc' hp
  refine ⟨hp,?_⟩
  rw [one_mul]
  simpa only [Stream.correction,view,atOffset,add_zero,Function.comp_apply] using! hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
