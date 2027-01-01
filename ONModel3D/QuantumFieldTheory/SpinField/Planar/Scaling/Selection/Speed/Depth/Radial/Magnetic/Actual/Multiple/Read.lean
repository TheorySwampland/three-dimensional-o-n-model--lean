module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition

/-! Evaluate the translated word sum as the linear difference
test. Only the signed series contributes because the base law
is homogeneous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}

open Window
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (layers)
open Asymptotics

variable {m K : ℕ} {H : Channel K A} {u : Letters A} {κ : ℝ} {D₀ : Detector A X}
    {p : ℕ → ℤ → Letters A} {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m H u κ D₀ p (layers Z))

variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b₀ : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ}
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D₀.pull H)


open Meet.Detection (signal)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

omit [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem read {U : Base ℕ X (Test.Dual A)} (hv : τ v (box n) ⊆ box N)
    (s k : ℕ) (i : ℤ) (x : X) (f : Reverse.Test A n) :
    Lattice.read ((Test.tests A).cylinders.words U R i) s k x v f =
      evaluate N (place hv f) (signal U R i s k (fun _ => x)) := by
  let φ := signal U R i s k (fun _ => x)
  let g := f ∘ crop (z := v) (W := box n) Subset.rfl
  change (∑ z, g z * φ ((Test.tests A).word (τ v (box n)) z)) =
    φ ((Test.tests A).expand (box N) (place hv f))
  have he := congrArg φ (Window.extend hv g)
  rw [show place hv f = g ∘ project hv from rfl]
  simp only [Tests.expand,map_sum,map_smul,smul_eq_mul] at he ⊢
  exact he

theorem word (hv : τ v (box n) ⊆ box N) (h₀ : τ 0 (box n) ⊆ box N)
    (s k : ℕ) (i : ℤ) (x : X) (f : Reverse.Test A n)
    (hh : Homogeneous (layers Z s i)) :
    Lattice.w ((Test.tests A).cylinders.words t R i) s k x v f =
      (difference hv h₀ f).compContinuousMultilinearMap
        (Kernel.functional (layer (R s)) i k) (fun _ => x) := by
  rw [Lattice.w,read hv,read h₀]
  let d := difference hv h₀ f
  change d (signal t R i s k (fun _ => x)) = _
  simp only [signal,FormalMultilinearSeries.add_apply,_root_.add_apply,map_add]
  suffices he : d (constFormalMultilinearSeries ℝ X ((t).law s i) k (fun _ => x)) = 0 by
    rw [he,zero_add]
    rfl
  cases k with
  | zero =>
    rw [constFormalMultilinearSeries_apply_zero,ContinuousMultilinearMap.uncurry0_apply]
    let hp := positive (h.source.floor s i) h.lower
    change (Test.sample (layers Z s i) hp).law ((Test.tests A).expand (box N) (place hv f)) -
      (Test.sample (layers Z s i) hp).law ((Test.tests A).expand (box N) (place h₀ f)) = 0
    rw [← Update.Clip.average_sample,← Update.Clip.average_sample,
      Drift.mean_place _ hh,Drift.mean_place _ hh,sub_self]
  | succ k => rw [constFormalMultilinearSeries_apply_succ,_root_.zero_apply,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
