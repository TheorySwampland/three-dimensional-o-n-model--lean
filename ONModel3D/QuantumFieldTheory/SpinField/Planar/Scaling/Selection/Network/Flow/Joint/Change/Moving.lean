module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Match

/-! The moving input at every positive level is the original
spread and dual pairing applied to the sampled column and its
right power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Filter Module
open Letter.Period Letter.Period.Magnetic.Germ
open Slot (Placement Room Local)
open Slot.Grid (vector block sample_block)
open Mark (Trace Bridge Linked panel gram observe)
open scoped Topology Classical Matrix

section

variable {ι K τ : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [dK : DecidableEq K]
    [Fintype τ] (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

omit [Fintype K] [Fintype τ] in
theorem array_read (A : (ι → ℝ) → (K → ℝ) →L[ℝ] τ → ℝ) (i : τ) (j : K) :
    array Z M A i j = sample Z M (fun z => A z (Pi.single j 1) i) := by
  have hs := Subsingleton.elim dK (fun a b : K => Classical.propDecidable (a = b))
  cases hs.symm
  rfl

theorem sampled_power {A : (ι → ℝ) → (K → ℝ) →L[ℝ] K → ℝ}
    (hA : AnalyticAt ℝ A 0) (n : ℕ) (j : K) :
    vector Z M (fun z => (A z ^ n) (Pi.single j 1)) =
      (array Z M A ^ n) *ᵥ Pi.single j 1 := by
  have hs := Subsingleton.elim dK (fun a b : K => Classical.propDecidable (a = b))
  cases hs.symm
  exact array_power Z M hA n j

end

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) (u : Wide)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ)
    (x : (ι → ℝ) → Table.Map F.Tone) (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

local notation "Q₀" => Separated.Quotient Z M

def inputAt (n : ℕ) (j : Fin r) (z : ι → ℝ) :=
  lift s u S (x z) ((power s u (x z) ^ (n+1)) (Pi.single j 1))

def baseAt (n : ℕ) (j : Fin r) : κ → Q₀ :=
  realArray Z M S *ᵥ (array Z M (solution s u ∘ x) *ᵥ
    ((array Z M (power s u ∘ x) ^ (n+1)) *ᵥ Pi.single j 1))

variable {s u x} (d : s.PeriodData) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
include d hx hx₀

omit [DecidableEq ι] in
theorem input_analytic (n : ℕ) (j : Fin r) : AnalyticAt ℝ (inputAt s u S x n j) 0 :=
  analytic_apply ((lift_analytic s u S).comp_of_eq hx hx₀)
    (analytic_apply (((power_analytic u d).comp_of_eq hx hx₀).pow (n+1)) analyticAt_const)

set_option maxHeartbeats 800000 in
theorem input_read {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)} {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y}
    (hp : F.Paid N F.bound)
    (hb : Bridge (J := Separated.Quotient Z M) F L (panel (J := Separated.Quotient Z M) F L D hd) ((Trace.jet Z M).diagram o u x)) (n : ℕ) (j : Fin r) :
    vector Z M (inputAt s u S x n j) = D (baseAt s u S x Z M n j) := by
  let y (z) := (power s u (x z) ^ (n+1)) (Pi.single j 1)
  let f := solution s u ∘ x
  have hy : AnalyticAt ℝ y 0 :=
    analytic_apply (((power_analytic u d).comp_of_eq hx hx₀).pow (n+1)) analyticAt_const
  have hf : AnalyticAt ℝ f 0 := (solution_analytic s u).comp_of_eq hx hx₀
  have hS : AnalyticAt ℝ (fun z => S (f z (y z))) 0 :=
    (S.analyticAt _).comp (analytic_apply hf hy)
  change vector Z M (fun z => (dual s u ∘ x) z (S (f z (y z)))) = _
  rw [sample_block Z M ((dual_analytic s u).comp_of_eq hx hx₀)
    hS,dual_read Z M s hp hx hx₀ hb]
  change D (vector Z M (fun z => S (f z (y z)))) = _
  rw [real_apply Z M S (analytic_apply hf hy),array_apply Z M hf hy]
  exact congrArg (fun v => D (realArray Z M S *ᵥ (array Z M f *ᵥ v)))
    (sampled_power Z M ((power_analytic u d).comp_of_eq hx hx₀) (n+1) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
