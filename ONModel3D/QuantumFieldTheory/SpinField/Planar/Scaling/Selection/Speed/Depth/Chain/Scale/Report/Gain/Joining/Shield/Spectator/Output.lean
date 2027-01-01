module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Runs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Collect

/-! Read the microscopic sequence as a stream indexed by the actual support fiber. The estimates do not depend on the fiber or its number of sites. -/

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

def coarse (w : Flow.Family) : ℝ := a.K^w.1 * expense κ a.L^Flow.count w.2

def fine (w : Flow.Family) : ℝ := a.D^w.1 * a.q^Flow.count w.2

def output (hS : IsRawField S) (z : Spacing → Spacing) (O : Set (Point 2))
    (u r : ℝ) (X : Finset Site) :
    Stream ν S z (fun n => spacing (a.clock n)) O
      (fun w : Fiber Φ u r X => a.coarse w.val)
      (fun w => a.fine w.val) (fun w => m w.val) where
  test w := a.trial O (drawing w.val)
  regular w n := (a.regular O (drawing w.val) n).1
  measured n Y := a.measured O n (fun W =>
    ∫ σ, W σ * project S z (spacing (a.clock n)) Y.val σ ∂ν.toMeasure)
  positive w := mul_nonneg (pow_nonneg (zero_le_one.trans a.enough) _)
    (pow_nonneg (zero_le_one.trans (expense_ge κ _)) _)
  bound w n σ := by
    have hb := (a.regular O (drawing w.val) n).2 σ
    rw [Flow.endpoints_form,Flow.marks_form] at hb
    exact hb
  high w := by
    filter_upwards [a.runs O w] with n hn Y
    let V : LocalBall (a.clock n) O := ⟨project S z (spacing (a.clock n)) Y.val,
      (bounded_project hS z _ Y.property.1).1,fun _ => Y.property.2 _,
      local_lattice hS z _ Y.property.1.2.1⟩
    exact hn.choose_spec.2.1 V
  total w := a.total O w

variable {μ : FieldLaw 2} {ι : Type} [Countable ι] [Nonempty ι]

theorem choose (hS : IsRawField S)
    (ht : Tendsto (fun n => law ν S z (spacing (a.clock n))) atTop (𝓝 μ))
    (O : Set (Point 2)) (u r : ℝ) (X : Finset Site)
    (Y : ι → Field 2 → ℝ) (hm : ∀ i, Measurable[info O] (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1) :
    ∃ v : Fiber Φ u r X → Field 2 → ℝ,
      (∀ w, Satisfies (a.output hS z O u r X) μ w (v w)) ∧
      ∀ i, Measurable fun w => ∫ ω, Y i ω * v w ω ∂μ.toMeasure :=
  (a.output hS z O u r X).collect hS ht Y hm hb

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
