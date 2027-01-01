module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Local
import Mathlib.Tactic.Ring

/-! Express tests of the signed error as finite-table pairings.
The formula uses exactly the words that appear in the stationary
limit and the measured equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (gap)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N : ℕ} {K : Channel k A} {u : Letters A} {κ : ℝ} {D : Detector A X}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {p z : ℕ → ℤ → Letters A}
    {F : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m K u κ D p z)

local notation "a" => size D p z w m
local notation "Q" => Test.samples h.lower h.source.floor
local notation "P" => Test.samples h.lower h.target.floor
local notation "t" => Row.base Q (Row.rows w J F) (D.pull K)
local notation "y" => fun s => gap D p z s 0
variable {L : ℕ → ℕ} {f : ∀ s, (↥(box (L s)) → A) → ℝ}

open Meet.Detection (signal signal_jet)

def deviation (D : Detector A X) (p z : ℕ → ℤ → Letters A)
    (W : ℤ → Reference.Expansion ℕ A X) (n s : ℕ) (i : ℤ)
    (S : Finset Site) (x : ↥S → A) :=
  entries (p s i) S x - jet (W i S x) n (fun s => gap D p z s 0) s

theorem entries_error (n s : ℕ) (i : ℤ) (S : Finset Site) (f : (↥S → A) → ℝ) :
    ∑ x, f x * deviation D p z ((Test.tests A).cylinders.words t R) n s i S x =
      (h.change s i - (jet R n y s i).2) ((Test.tests A).expand S f) := by
  rw [Tests.expand,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : jet ((Test.tests A).cylinders.words t R i S x) n y s =
      (Test.tests A).cylinders.entry S x (jet (signal t R i) n y s) :=
    Green.observe_jet (fun _ => (Test.tests A).cylinders.entry S x) (signal t R i) n y s
  rw [deviation,he,signal_jet,Tests.entry,map_smul,smul_eq_mul]
  change f x * (entries (p s i) S x -
      ((Q s i).law+(jet R n y s i).2) ((Test.tests A).word S x)) =
    f x * ((P s i).law-(Q s i).law-(jet R n y s i).2) ((Test.tests A).word S x)
  rw [_root_.add_apply,_root_.sub_apply,_root_.sub_apply,
    (P s i).law_word,sub_add_eq_sub_sub]


omit [MeasurableSpace A] [BorelSpace A] in
theorem extend {S T : Finset Site} (hi : S ⊆ T) (f : (↥S → A) → ℝ) :
    (Test.tests A).expand S f = (Test.tests A).expand T (f ∘ project hi) := by
  rw [Tests.expand,Tests.expand,← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) («t» := Finset.univ) (g := project (A := A) hi)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(Test.tests A).split S T hi,Finset.smul_sum]
  exact Finset.sum_congr rfl fun z hz => by rw [Function.comp_apply,(Finset.mem_filter.mp hz).2]

theorem test_error (n s : ℕ) (i : ℤ) {S : Finset Site} {M : ℕ} (hi : S ⊆ box M)
    (f : (↥S → A) → ℝ) :
    ∑ x, f x * deviation D p z ((Test.tests A).cylinders.words t R) n s i S x =
      evaluate M (f ∘ project hi) (h.change s i - (jet R n y s i).2) := by
  rw [entries_error h,extend hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
