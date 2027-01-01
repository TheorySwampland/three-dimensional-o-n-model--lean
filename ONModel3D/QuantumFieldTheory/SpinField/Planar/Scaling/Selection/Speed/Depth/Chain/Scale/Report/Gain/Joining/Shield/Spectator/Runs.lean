module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Stage

/-! On each fixed graph the multiplier agrees eventually with the open program for every exterior observation and with the closed value on constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

open Acceleration.Support (Fiber)
open Zoom (response)
variable {Φ : Flow.Frame κ} {u r : ℝ} {X : Finset Site} {m : Flow.Family → ℝ}

namespace Stage
variable (a : Stage hν e F G Φ R B m)

include a in
theorem valid (w : Fiber Φ u r X) : Valid Φ.protect B (drawing w.val) := by
  rw [← a.ratio]
  exact Flow.valid_draw a.fit.one Φ.ratio_ge a.fit.ratio (fun _ => rfl) w.property.1

theorem runs (O : Set (Point 2)) (w : Fiber Φ u r X) :
    ∀ᶠ n in atTop, ∃ h : Fits R (a.clock n) Φ.protect B (drawing w.val),
      (∫ σ, a.trial O (drawing w.val) n σ ∂ν.toMeasure) =
        Tree.read hν e F G R (a.clock n) Φ.protect B (drawing w.val) ∧
      (∀ v : LocalBall (a.clock n) O, |∫ σ, a.trial O (drawing w.val) n σ * v.val σ ∂ν.toMeasure| ≤
        a.D^w.val.1 * a.q^Flow.count w.val.2) ∧
      ∀ (g : Place R Φ.protect B (drawing w.val) none O) (v : LocalBall (a.clock n) O),
        (∫ σ, a.trial O (drawing w.val) n σ * v.val σ ∂ν.toMeasure) = opened hν e F G h g v := by
  filter_upwards [a.ready _ (a.valid w)] with n hn
  obtain ⟨h,hs⟩ := hn
  obtain ⟨he,hb,hr⟩ := (fibers hν e F G R (a.clock n) Φ.protect B O a.enough
    (D := a.D) (L := a.L) (q := a.q) (code R (a.clock n) B (drawing w.val))).choose_spec.2.2 h hs rfl
  refine ⟨h,he.trans (read_eq hν e F G h).symm,fun v => (hb v).trans_eq ?_,hr⟩
  rw [Flow.endpoints_form,Flow.marks_form]
  rfl

theorem total (O : Set (Point 2)) (w : Fiber Φ u r X) :
    Tendsto (fun n => ∫ σ, a.trial O (drawing w.val) n σ ∂ν.toMeasure) atTop (𝓝 (m w.val)) :=
  (a.identifies w.val w.property.1 w.property.2.1).congr'
    ((a.runs O w).mono fun _ hn => hn.choose_spec.1.symm)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
