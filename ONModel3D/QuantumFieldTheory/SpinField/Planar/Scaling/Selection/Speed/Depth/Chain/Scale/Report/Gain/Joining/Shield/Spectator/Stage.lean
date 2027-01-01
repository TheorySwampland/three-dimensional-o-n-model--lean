module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Fibers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Density
import Mathlib.Tactic.Linarith

/-! Package the microscopic tests on a common clock. Tests for all supported families are Borel at each time by finite rounding of the drawing. -/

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

structure Stage (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ j, κ → Test j) (G : ℕ → κ → Outer)
    (Φ : Flow.Frame κ) (R : Spacing) (B : ℕ) (M : Flow.Family → ℝ) where
  fit : Flow.Fit Φ
  ratio : Φ.ratio.val = B
  clock : ℕ → ℝ
  K : ℝ
  L : ℝ
  D : ℝ
  q : ℝ
  enough : 1 ≤ K
  ready : ∀ {s : Shape} (x : Data s), Valid Φ.protect B x →
    ∀ᶠ n in atTop, ∃ h : Fits R (clock n) Φ.protect B x, Series hν e F G h K L D q
  identifies : ∀ w : Flow.Family, Flow.Legal Φ.protect Φ.ratio.val w.2 → Φ.Tuned w →
    Tendsto (fun n => Tree.read hν e F G R (clock n) Φ.protect B (drawing w)) atTop (𝓝 (M w))

namespace Stage
variable (a : Stage hν e F G Φ R B m)

def trial (O : Set (Point 2)) (x : Data s) (n : ℕ) : Observable :=
  (fibers hν e F G R (a.clock n) Φ.protect B O a.enough
    (D := a.D) (L := a.L) (q := a.q) (code R (a.clock n) B x)).choose

theorem regular (O : Set (Point 2)) (x : Data s) (n : ℕ) :
    IsBoundedObservable (a.trial O x n) ∧ ∀ σ, |a.trial O x n σ| ≤
      a.K^endpoints s * expense κ a.L^marks s :=
  let h := (fibers hν e F G R (a.clock n) Φ.protect B O a.enough
    (D := a.D) (L := a.L) (q := a.q) (code R (a.clock n) B x)).choose_spec
  ⟨h.1,h.2.1⟩


omit [Fintype κ] in
theorem via_code {A : ℝ} (R : Spacing) (T : ℝ) (hA : 2 ≤ A) (hB : A^2 < (B:ℝ))
    (g : ∀ s, Code s → ℝ) (h : ∀ w : Fiber Φ u r X, Flow.Legal A B w.val.2) :
    Measurable fun w : Fiber Φ u r X => g _ (code R T B (drawing w.val)) := by
  have hb : 1 ≤ (B:ℝ) := by nlinarith
  have hm : Measurable fun w : Fiber Φ u r X =>
      (⟨w.val,h w⟩ : {w : Flow.Family // Flow.Legal A B w.2}) :=
    measurable_subtypeVal.subtype_mk
  exact (Flow.measurable_drawn (one_lt_two.trans_le hA) hb hB
    (F := fun s x => g s (code R T B x))
    (fun s => (measurable_of_countable (g s)).comp (measurable_code R T hA hB))).comp hm

theorem measured (O : Set (Point 2)) (n : ℕ) (f : Observable → ℝ) :
    Measurable fun w : Fiber Φ u r X => f (a.trial O (drawing w.val) n) := by
  have hB := a.fit.ratio
  rw [a.ratio] at hB
  have ha : 2 ≤ Φ.protect := (by norm_num : (2:ℝ) ≤ 4096).trans a.fit.protect
  exact via_code R (a.clock n) ha hB
    (fun s c => f (fibers hν e F G R (a.clock n) Φ.protect B O a.enough (s := s)
      (D := a.D) (L := a.L) (q := a.q) c).choose)
    (fun w => by rw [← a.ratio]; exact w.property.1)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
