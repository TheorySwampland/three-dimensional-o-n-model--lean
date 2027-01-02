module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Resources

/-! Use the same visit for the child and the preceding reference
layer. Stability and transfer are read from the original expansion
on both observation boxes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Filter Finset Real Critical Reference TreeJet Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Exchange.Cost (Rate)
open scoped Classical Topology

variable {l : Filter ℕ} {N : ℕ → ℕ}

theorem earlier : Tendsto (fun z : ℕ × ℕ => (z.1,z.2-1)) (late l N) (late l N) := by
  refine tendsto_def.mpr fun S hS => ?_
  obtain ⟨d,h⟩ := (later_iff (l := l) (T := N) (f := fun s j => (s,j) ∈ S)).mp hS
  refine (later_iff (l := l) (T := N) (f := fun s j => (s,j-1) ∈ S)).mpr ⟨d+1,?_⟩
  filter_upwards [h] with s hs j hj
  exact hs _ (mem_Icc.mpr (by have := mem_Icc.mp hj; omega))

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m k s j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {ν : State} {t : Rate k}

structure Access (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (U : ℤ → Expansion ℕ (A × Tag.Bits) X) (t : Rate k) (w : Expense.Price ν m t.high)
    (a s j : ℕ) : Prop where
  stage : Expense.Available w hc β U k t.power s j
  survey : ∀ h : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    Exchange.Window.Resources K t j h x
  transfer : ∀ h : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    Transferable K (TreeJet.Layout.budget m a) j k (t.s j) (Wedge.tolerance k) (t.τ j)
      (table h (Layout.domain m j) x)
  stable : ∀ h : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
    StableLaw K (TreeJet.Layout.budget m a) j k (t.s j) (Wedge.tolerance k) (t.τ j)
      (table h (Layout.domain m j) x)

theorem access (hp : Production l N K U) (hc : Meet.Mixing.Interior K)
    (hr : Respects β K) (hi : Expense.Internal l N β U)
    (hf : Exchange.Forward l N K U) (hs : Exchange.Shifted l N U)
    (w : Expense.Price ν m t.high) (a : ℕ) :
    ∀ᶠ z in late l N, Access hc β U t w a z.1 z.2 := by
  have hd := Wedge.tolerance_pos k
  let B := TreeJet.Layout.budget m a
  have he := later_iff.mpr (Exchange.Window.resources (t := t) hp hc hr hi hf hs w)
  filter_upwards [he,hp.transferable B k t.low_pos hd (Exchange.Cost.half k) (t.power+10),
    hp.stable B k t.low_pos hd (t.power+10)] with z hh ht hu
  exact ⟨hh.1,hh.2,fun h x hx => ht h x hx _,
    fun h x hx => hu h x hx _ (Layout.domain_bound le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
