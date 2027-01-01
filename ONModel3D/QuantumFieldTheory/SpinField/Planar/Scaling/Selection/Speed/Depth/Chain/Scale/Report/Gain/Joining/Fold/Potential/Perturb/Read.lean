module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Placed

/-! Convert the sums of the physical layers into the actual Hilbert values before extracting coefficients. -/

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

open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Polynomial (Converges)
variable {x : ℕ → X} {ξ : X} {N J : ℕ} {B : ℝ}
    {V : Fields X p.q} {T : Laws A X S}

def potential (j : ℕ → ℕ) (Y : Fields X p.q) (s : Time) (n : ℕ) (x : X) :
    Hilbert (state p j s) := Y (j s.1) x n (slot p.R j s)

def functional (j : ℕ → ℕ) (F : Laws A X S) (s : Time) (n : ℕ) (x : X) :
    Reverse.Row A (S (j s.1)) := F (j s.1) x n (slot p.R j s)

omit [Nonempty A] in
theorem sum_pair {q : Letters A} {U W : ℕ → Update.Layers A}
    {X Y : ℕ → Hilbert q} (hU : ∀ i < N, Converges q (U i) (X i))
    (hW : ∀ i < N, Converges q (W i) (Y i)) (a t : ℝ) :
    summed q ((∑ i : Fin N, t^(i.val+1) • U i.val) +
      a • ∑ i : Fin N, t^(i.val+1) • W i.val) =
      (∑ i : Fin N, t^(i.val+1) • X i.val) + a • ∑ i : Fin N, t^(i.val+1) • Y i.val := by
  let r (i : Fin N) := t^(i.val+1)
  have hs := Converges.sum (fun i : Fin N =>
    combine (hU i.val i.isLt) (hW i.val i.isLt) a) r
  simp only [r,smul_add,smul_comm _ a,sum_add_distrib,← smul_sum] at hs
  exact hs

variable (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)

include b in
set_option maxHeartbeats 3200000 in
theorem field_read (h : Position l g y p.R j (state p j) p.q x)
    (h' : Position l g y p.R j (state p j) p.q (fun s => x s+y s^J • ξ)) (B : ℝ) :
    ∀ᶠ s in slice l y B,
      Pick.difference (potential p j p.Y s) (potential p j V s) (x s.1) ξ N J (y s.1) =
      summed (state p j s) (Placement.field hκ p.lower p.Y p.R j y
        (fun s => x s+y s^J • ξ) N s) -
      summed (state p j s) (field hκ p.lower p.Y V p.R j y x N J s) := by
  have h₀ := eventually_all.mpr fun i : Fin N =>
    (Polynomial.Series.field_converges p.series i.val).and (field_converges b i.val)
  have hl := Residual.time_limit l y B
  filter_upwards [h.interior B,hl.eventually h.small,hl.eventually h'.small,
    hl.eventually (h.tends.eventually h₀)] with s hi hx hx' he
  let L (Y : Fields X p.q) (u : X) (n : ℕ) :=
    Jet.layers hκ (p.lower (j s.1)) (Y (j s.1) u) n (slot p.R j s)
  have h₁ := Converges.sum (p := state p j s)
    (f := fun i : Fin N => L p.Y (x s.1+y s.1^J • ξ) i.val)
    (g := fun i : Fin N => potential p j p.Y s i.val (x s.1+y s.1^J • ξ))
    (fun i : Fin N => (he i).1 _ hx' _ hi.upper.le)
    (fun i => (y s.1^8)^(i.val+1))
  have h₂ := sum_pair (N := N) (q := state p j s)
    (U := L p.Y (x s.1)) (W := L V (x s.1))
    (X := fun n => potential p j p.Y s n (x s.1)) (Y := fun n => potential p j V s n (x s.1))
    (fun i hi' => (he ⟨i,hi'⟩).1 _ hx _ hi.upper.le)
    (fun i hi' => (he ⟨i,hi'⟩).2 _ hx _ hi.upper.le) (y s.1^J) (y s.1^8)
  exact congrArg₂ (· - ·) h₁.symm h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
