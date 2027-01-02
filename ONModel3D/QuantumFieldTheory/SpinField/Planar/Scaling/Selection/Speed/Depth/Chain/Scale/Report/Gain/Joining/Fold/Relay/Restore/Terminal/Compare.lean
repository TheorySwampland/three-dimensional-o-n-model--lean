module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Physical

/-! The original and terminal readings give local factors on precisely the same free cubes. Their relative comparison retains the center prediction as its own input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1800000

open Critical MeasureTheory NonGaussian Reference Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open TreeJet (Kernel Model)
open TreeJet.Entry (sample)
open TreeJet.Layout (sensor)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ]
    {ε D β η C δ H c : ℝ} {m N j B n i L l : ℕ} {p x : Site} {R ρ r : Spacing}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g g₁ g₀ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n} {hp : ‖p‖ ≤ width m}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

open WordJet
open Meet.Marker (word)
open TreeJet.Replace (Factors localize word_bounded)
open Relay.Relative (CutPrice ClearAt)

theorem predicted {S : Finset Site} {J : Type} [Fintype J]
    (P : Sensor A 0 L) (W : Kernel (↥S → A) J) (z : Site) {f : J → ℝ}
    (hf : ∀ o, |f o| ≤ C) (n : ℕ) : prediction (W.shifted P z f) n ≤ C := by
  have hb := W.shifted_bounded P z f
  have ht := (W.value_test P hf).comp (StatisticalMechanics.continuous_shift (-z)).measurable
  rw [prediction_wall hb.1]
  refine (integral_mono ((hb.gibbsAverage _).integrable _).abs
    (integrable_const C) (fun σ => ?_)).trans_eq ?_
  · exact ht.mean (StatisticalMechanics.updateLaw betaChi (box (n-1)) σ).toMeasure
  rw [integral_const,probReal_univ,one_smul]

theorem Close.compare (hr : Close h hi P Q g₁ g C η) (hd : Resolved hν h hi P g D δ)
    (hL : (B:ℝ)^n ≤ R.val*width L) (z : κ) (w : (b.outer z).support) :
    Relative.Comparison (fun _ => d) (read (h.rear hi z w) P T g)
      (read (h.rear hi z w) P T g₁) (max C D) η := by
  have h₀ := Relative.comparison_of_frame (hd.rear z w)
  have hx (k : Fin w.val.val.length) : radius (w.val.val.outer k) ≤ 4 :=
    (Flow.Pattern.inverted_high w.val k).2.le
  refine ⟨h₀.right,⟨?_,?_⟩,fun k => (h₀.second k).trans (le_max_right ..),?_,?_⟩
  · intro k
    exact (TreeJet.Entry.sample K _ ((h.rear hi z w).item k).within).shifted_bounded _ _ _
  · intro k
    exact h.plan.leg_housed hi hL h.interior P (hx k) (g₁
      (mark p b.unit v (w.val.val.outer k) (w.val.val.label k)))
  · intro k
    exact (predicted P (TreeJet.Entry.sample K _ ((h.rear hi z w).item k).within)
      (Layout.site L p R M (w.val.val.outer k)) (hr.cap
        (mark p b.unit v (w.val.val.outer k) (w.val.val.label k))) d).trans (le_max_left ..)
  intro k
  let f := read (h.rear hi z w) P T g
  let f' := read (h.rear hi z w) P T g₁
  change prediction (f k - f' k) d ≤ η
  rw [show f k-f' k = (-1:ℝ) • (f' k-f k) by rw [neg_one_smul,neg_sub],
    prediction_smul,abs_neg,abs_one,one_mul]
  exact (hr.leg (hx k) (rear_mem b z w k) (w.val.val.label k)).cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
