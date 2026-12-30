module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
import Mathlib.Tactic.Abel

/-! Superposition of the direct sources and the low columns. The
one-step error of an arbitrary low trajectory is exactly the next
advance of its recurrence residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

section Equation

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {r : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {n : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℝ E]

def force (b : ℕ → ℕ → E) (j : ℕ) : E := ∑ i ∈ range (j+1), b i j

def error (M : ℕ → ℕ → E →ₗ[ℝ] E) (b : ℕ → ℕ → E) (u : ℕ → E) (j : ℕ) : E :=
  u j-(∑ i ∈ range j, M i j (u i))-force b j

def direct (W : ∀ _ j : ℕ, Hilbert (q j)) (j : ℕ) : Hilbert (q j) :=
  ∑ i ∈ range (j+1), W i j

def response (L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)) (u : ℕ → E) (j : ℕ) : Hilbert (q j) :=
  ∑ i ∈ range j, L i j (u i)

def field (L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)) (W : ∀ _ j : ℕ, Hilbert (q j))
    (u : ℕ → E) (j : ℕ) : Hilbert (q j) := response L u j+direct W j

variable {hh : ∀ i, Homogeneous (q i)} {hq : ∀ i S x, 0 < entries (q i) S x}
    {hs : ∀ i < n, K.push (q i) = q (i+1)} {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}
    {M : ℕ → ℕ → E →ₗ[ℝ] E} {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)}
    {Z : ∀ i, Hilbert (q i)} {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q j)}

theorem initial (h : Couple.Expansion hh hq hs Λ M L Z b W) (u : ℕ → E) :
    field L W u 0 = Z 0 := by
  rw [field,response,direct,sum_range_zero,zero_add,sum_range_one]
  exact h.start 0 (Nat.zero_le _)

theorem equation (h : Couple.Expansion hh hq hs Λ M L Z b W) (u : ℕ → E)
    (j : ℕ) (hj : j < n) :
    field L W u (j+1) = advance (hh j) (hq j) (hs j hj) (field L W u j) +
      Z (j+1) + advance (hh j) (hq j) (hs j hj) (Λ j (error M b u j)) := by
  let P := advance (hh j) (hq j) (hs j hj)
  have h₁ : response L u (j+1) = P (response L u j) -
      P (Λ j (∑ i ∈ range j, M i j (u i))) + P (Λ j (u j)) := by
    unfold response
    rw [sum_range_succ,h.first j hj]
    simp only [map_sum,← sum_sub_distrib]
    refine congrArg (· + P (Λ j (u j))) (sum_congr rfl fun i hi => ?_)
    rw [h.next i j hj (mem_range.mp hi),map_sub]
  have h₂ : direct W (j+1) = P (direct W j)-P (Λ j (force b j))+Z (j+1) := by
    unfold direct force
    rw [sum_range_succ,h.start _ hj]
    simp only [map_sum,← sum_sub_distrib]
    refine congrArg (· + Z (j+1)) (sum_congr rfl fun i hi => ?_)
    rw [h.step i j hj (Nat.le_of_lt_succ (mem_range.mp hi)),map_sub]
  rw [field,h₁,h₂,field,error]
  unfold P
  simp only [map_add,map_sub]
  abel

end Equation

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

variable {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)} {M : ℕ → ℕ → E →ₗ[ℝ] E}
    {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q j)} {Z : ∀ i, Hilbert (q i)}
    {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q j)}

def series (Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)) (z : ℕ → ∀ r, Word B r → ℝ)
    (i j : ℕ) : Hilbert (q j) :=
  h.run Λ i (summed (q i) (z i)) (removed m n P U π i (z i)) j

/-- The kernels are reused verbatim when the input is changed. -/
theorem replace (h₀ : Couple.Expansion h.homogeneous (fun i => (h.reported i).entries_pos)
    h.push Λ M L Z b W) (z : ℕ → ∀ r, Word B r → ℝ) :
    Couple.Expansion h.homogeneous (fun i => (h.reported i).entries_pos) h.push Λ M L
      (fun i => summed (q i) (z i)) (fun i => removed m n P U π i (z i)) (series h Λ z) := by
  refine ⟨h₀.first,h₀.next,fun i _ => h.run_start _ _ _,fun i j hj hij => ?_⟩
  rw [series,h.run_step hij,h.next_eq hj]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
