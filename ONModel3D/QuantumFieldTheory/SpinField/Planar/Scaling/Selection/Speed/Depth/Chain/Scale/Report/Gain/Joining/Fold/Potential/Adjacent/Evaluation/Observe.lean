module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step

/-! Evaluate the two genuine marked readings and the changing direction of the same physical renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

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
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open WordJet PowerSeries
open Actual.Ancestor
open Actual.Reverse (Test)
open Actual.Overlap

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

theorem tangent_eq (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (n s : ℕ) (hp : 0 < y s) :
    tangent p j x ξ y n s = velocity (reparam p (j s)) n (x s) ξ (y s^16) := by
  unfold tangent vector change Neighbor.reset scan
  rw [extract_const_smul,velocity_eq,smul_smul,← mul_inv,← pow_add]
  exact inv_smul_smul₀ (pow_pos hp _).ne' _

def firstSample (n s : ℕ) (hn : a ≤ S s) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) (t : ℝ) :=
  reading hκ p.lower p.F (d.V i) s (p.R s+1) n hn hu f (t • x)

def secondSample (n s : ℕ) (hn : a ≤ S (s+1)) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) (t : ℝ) :=
  ∑ b, B.toBasis.repr (velocity (reparam p s) n x (B i) t) b *
    reading hκ p.lower p.F (d.V b) (s+1) (p.R (s+1)) n hn hu f
      (Coordinate.curve n (reparam p s) x t)

set_option maxHeartbeats 1200000 in
theorem first_fit (hk : k < n) (s : ℕ) (hn : a ≤ S s) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) :
    Fits k ((2*n)^2)
      (Insert.after hκ p.lower p.F (d.columnAt (B i)) s x (p.R s) hn hu f)
      (firstSample p d n s hn hu f i x) := by
  rw [d.columnAt_basis]
  have ht : FormalMultilinearSeries.id ℝ X 0 0 = 0 := by
    ext
    rw [FormalMultilinearSeries.id_apply_zero,_root_.zero_apply]
  have he := actual hκ p.lower p.F (d.V i) s (p.R s+1)
    (fun m => (p.series.built s).backward m (p.R s+1))
    (fun m => ((d.solved i).graded s m (p.R s+1)).1) hk ht x hn hu f
  refine (push x he).congr (fun _ _ => rfl) (fun t => ?_)
  rw [Overlap.Interpolation.curve_id (by omega : 0 < n)]
  rfl

set_option maxHeartbeats 1300000 in
theorem second_fit (hk : k < n) (s : ℕ) (hn : a ≤ S (s+1)) (hu : u ≤ a)
    (f : Test A a) (i : I) (x : X) :
    Fits k ((2*n)^2)
      (Lag.pull B.toBasis (reparam p s)
        (fun b => formal hκ p.lower p.F (d.columnAt (B b)) (s+1) (p.R (s+1)) hn hu f)
        x (B i)) (secondSample p d n s hn hu f i x) := by
  refine pull B.toBasis _ _ _ (f := fun b t =>
    reading hκ p.lower p.F (d.V b) (s+1) (p.R (s+1)) n hn hu f
      (Coordinate.curve n (reparam p s) x t)) hk (fun b => ?_)
  rw [d.columnAt_basis]
  exact actual hκ p.lower p.F (d.V b) (s+1) (p.R (s+1))
    (fun m => (p.series.built (s+1)).backward m (p.R (s+1)))
    (fun m => ((d.solved b).graded (s+1) m (p.R (s+1))).1)
    hk (Actual.Row.forward_zero ..) x hn hu f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
