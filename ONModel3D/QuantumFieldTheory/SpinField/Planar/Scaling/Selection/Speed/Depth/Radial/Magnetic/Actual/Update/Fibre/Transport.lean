module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Response

/-! Reading conditional responses on grouped records recovers the
posterior coefficients on fine words. The same identity applies to
the central potential test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open PowerSeries UniqueCFT.Report Reference
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (kernel table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (group combine extract le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {X I Y : Type} [Fintype X] [Fintype Y] {p : Law X} {u : X → I}

theorem transport {q : Law Y} {a : X → Y} {x : X}
    (h : ∀ g, expect p u (g ∘ a) x = q.mean g)
    (E f : Y → ℝ) (n : ℕ) :
    response p u n (E ∘ a) (f ∘ a) x = coeff n (Meet.Taylor.response q E f) := by
  have hs (g : Y → ℝ) : raw p u (E ∘ a) (g ∘ a) x = Meet.Taylor.series q E g := by
    ext i
    rw [raw,Meet.Taylor.series_coeff,Meet.Taylor.series_coeff]
    exact h (fun y => g y * (E y^i / i.factorial))
  exact congrArg (coeff n) (congrArg₂ (fun v w : PowerSeries ℝ => v*w⁻¹) (hs f) (hs 1))

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m s : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q : Letters A} {r : Route A (Word A m)}
    {L : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    (t : Track A r L b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x)

def fine (x : Word (Word A m × U) s) := (group A s m).symm (Prod.fst ∘ x)

include t hr in
theorem read (x : Word (Word A m × U) s) (f : Word A (combine s m) → ℝ) :
    expect (tape (blockTable q hq m s) L) (lastWord b) (f ∘ fine) x =
      ((table q hq (box (combine s m))).posterior
        (kernel (Meet.Terminal.support hc s)) (lastWord b x)).mean f := by
  refine (t.posterior (blockTable q hq m s) (f ∘ (group A s m).symm) x).trans ?_
  rw [block_posterior hr]
  simp [Function.comp_def]

include t hr in
theorem posterior (x : Word (Word A m × U) s) (H : Layers A) (n : ℕ)
    (f : Word A s → ℝ) :
    response (tape (blockTable q hq m s) L) (lastWord b) n
      (energy H (combine s m) ∘ fine) ((f ∘ extract (le_combine s m)) ∘ fine) x =
        Update.posterior hc hq s n H f (lastWord b x) := by
  rw [transport (read t hr hq x),posterior_coeff]
  rfl

include t hr in
theorem potential (x : Word (Word A m × U) s) (H : Layers A) (n : ℕ) :
    ((n:ℝ)+1)⁻¹ * response (tape (blockTable q hq m s) L) (lastWord b) n
      (energy H (combine s m) ∘ fine) (central m s H ∘ fine) x =
        Update.potential hc hq s n H (lastWord b x) := by
  rw [transport (read t hr hq x),potential_coeff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
