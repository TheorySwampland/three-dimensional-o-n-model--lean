module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Unit

/-! Read a physical column or background field at its actual slot on a common interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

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

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)
open Actual.Update.Power (Form)
open Residual (scale_slice time_limit)

variable {x : ℕ → X} {ξ : X} {n k : ℕ} {B B' : ℝ} {ρ : Time → Time}
    {Y V : Fields X p.q} {T : Laws A X S} {z : Time → Letters A}
    {hh : ∀ i, Homogeneous (z i)}

def read (j : ℕ → ℕ) (Y : Fields X p.q) (ρ : Time → Time) (z : Time → Letters A)
    (s : Time) := move (z s) (Perturb.potential p j Y (ρ s))

variable (hρ : Tendsto ρ (slice l y B) (slice l y B'))
    (he : ∀ᶠ s in slice l y B, Perturb.state p j (ρ s) = z s)
    (hs : ∀ s, (ρ s).1 = s.1)

include hρ he hs

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem sum (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hY : ∀ n, ∀ᶠ s in g, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*p.R s,
      Converges (p.q s i) (Jet.layers hκ (p.lower s) (Y s x) n i) (Y s x n i))
    (n : ℕ) :
    ∀ᶠ s in slice l y B, summed (z s) (Placement.field hκ p.lower Y p.R j y x n (ρ s)) =
      evaluate (read p j Y ρ z s) (x s.1) n (y s.1) := by
  have h₀ := eventually_all.mpr fun i : Fin n => hY i.val
  have ht := (time_limit l y B').comp hρ
  filter_upwards [hρ.eventually (Residual.inside hy hr B'),he,ht.eventually hx,
    ht.eventually (hj.eventually h₀)] with s h₁ he hx h₂
  rw [← hs s]
  let U := fun i => Jet.layers hκ (p.lower (j (ρ s).1)) (Y (j (ρ s).1) (x (ρ s).1))
    i (slot p.R j (ρ s))
  have hu (i : ℕ) (hi : i < n) := h₂ ⟨i,hi⟩ _ hx _ h₁.upper.le
  exact move_sum (P := Perturb.potential p j Y (ρ s)) (x := x (ρ s).1) (U := U)
    (n := n) he hu (y (ρ s).1)

omit hρ hs in
theorem forms :
    ∀ᶠ s in slice l y B, ∀ i < n, Form (i+1) (read p j p.Y ρ z s i) :=
  he.mono fun s he i _ => move_form (P := Perturb.potential p j p.Y (ρ s)) he
    (Perturb.Pick.form (p.u i)
      ((p.series.built (j (ρ s).1)).forward i (slot p.R j (ρ s))))

theorem column [FiniteDimensional ℝ X] [l.NeBot]
    (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)
    (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hξ : ‖ξ‖ ≤ 1) (hB' : 0 < B') (k n : ℕ) :
    Error (slice l y B) (fun s => y s.1) hh k (fun s =>
      evaluate (direction (read p j p.Y ρ z s) ξ) (x s.1) n (y s.1) -
      evaluate (read p j V ρ z s) (x s.1) n (y s.1)) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  refine Error.evaluate (P := fun s => direction (read p j p.Y ρ z s) ξ)
    (W := read p j V ρ z) (x := fun s => x s.1) (scale_slice hy B) (fun i _ => ?_)
  have ht := Perturb.unit p b hj hy hr hx hξ hB' i k
  have hr₀ := Error.move (H := Perturb.potential p j p.Y) (T := Perturb.potential p j V)
    (u := fun s => x s.1) (ξ := ξ) (n := i) (hr := hh)
    (Error.make ht.2) hρ he
  simp only [hs] at hr₀
  exact hr₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
