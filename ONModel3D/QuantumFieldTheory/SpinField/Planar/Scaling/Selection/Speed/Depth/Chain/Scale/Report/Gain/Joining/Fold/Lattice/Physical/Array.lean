module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Hole.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor

/-! Transport a finite private readout into the original spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical

open Finset MeasureTheory
open UniqueCFT.Report (Law Reads)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (Reported reader repeated_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop atSite atSite_inj move_inside)
open Chain.Scale.Report.Gain.Carrier.Tier (sum_inj)
open Chain.Scale.Report.Gain.Temporal (near_support remote_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open StatisticalMechanics (move shift)
open Word.Survey (Sheet innerSheet)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {L n m j N : ℕ} {P : Sensor A 0 L}
    {f : Word A n → ℝ} {e : Site} {ν : ProbabilityMeasure Ω} {κ δ : ℝ}

def response (P : Sensor A 0 L) (f : Word A n → ℝ) (σ : Ω) := (P.array n σ).mean f

theorem response_measurable (P : Sensor A 0 L) (f : Word A n → ℝ) :
    Measurable (response P f) := by
  unfold response Law.mean
  exact Finset.measurable_sum _ fun y _ => (P.weight_test y).1.mul_const _

theorem response_le {b : ℝ} (hf : ∀ y, |f y| ≤ b) (σ : Ω) : |response P f σ| ≤ b := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ y, (P.array n σ).mass y * b)
    (sum_le_sum fun y _ => ?_) ?_)
  · rw [abs_mul,abs_of_pos ((P.array n σ).positive y)]
    exact mul_le_mul_of_nonneg_left (hf _) ((P.array n σ).positive y).le
  rw [← sum_mul,Law.total,one_mul]

theorem response_support (P : Sensor A 0 L) (f : Word A n → ℝ) :
    DependsOn (response P f) (box (n * width L + L) : Set Site) :=
  near_support P (le_refl n) f

theorem response_sub (P : Sensor A 0 L) (f g : Word A n → ℝ) (σ : Ω) :
    response P (f-g) σ = response P f σ - response P g σ := by
  simp only [response,Law.mean,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem response_crop (hr : Repeated L P.read) (h : StatisticalMechanics.move e (box n) ⊆ box N)
    (f : Word A n → ℝ) (σ : Ω) :
    response P (f ∘ crop h) σ = response P f (StatisticalMechanics.shift (width L • e) σ) := by
  have ht := sum_inj (atSite_inj h) (fun i : ↥(box N) => (P.read σ i.val).mass)
    (fun i => (P.read σ i.val).total) f
  refine ht.trans ?_
  have hs (i : ↥(box n)) :
      P.read (StatisticalMechanics.shift (width L • e) σ) i.val = P.read σ (atSite h i).val := by
    simpa only [center,zero_add,atSite] using repeated_read hr e i.val σ
  change _ = ∑ y : Word A n, (∏ i : ↥(box n),
    (P.read (StatisticalMechanics.shift (width L • e) σ) i.val).mass (y i))*f y
  simp only [hs]

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Reference.Letters A}

theorem response_integral (h : Reported ν q P κ δ) (f : Word A n → ℝ) :
    ∑ y, Reference.entries q (box n) y * f y = ∫ σ, response P f σ ∂ν.toMeasure := by
  rw [← h.draw]
  exact (Meet.Mixing.Private.integral (reader P) ν (box n) f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Physical
end
