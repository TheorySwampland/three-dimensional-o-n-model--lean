module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Experiment

/-! At radius r the microscopic energy consists of one log tilt
and the sum of true translated corner readings at radius ⌊r/3⌋.
The first few layers are set to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (width index center)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child combine offset index_iff child_mem)
open Reflect.Trial (rungAt rung_centered)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

local notation "Check" => Stress.Fixed.Gap.Report.Test
open Growth.Private (Volume)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m L : ℕ} {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L}
    {p : Reference.Letters A} {κ δ : ℝ}

def energy (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (W : Site → Word A m → ℝ)
    (v : Site) (ℓ : ℕ) (w : Site → Word A m) (σ : Ω) :=
  W v (w v) + ∑ a : ↥(box m),
    carry L (child m v a) (rung P (level ν L (gen L)) ℓ) (unpack w) σ

def value (a : Volume ν A U m) (P : Sensor A 0 L) (W : Site → Word A m → ℝ)
    (v : Site) (r : ℕ) (x : Ω × a.State) :=
  if 9 ≤ r then energy ν P W v (r/3) (a.input x.2) x.1 else 0

theorem test (a : Volume ν A U m) (h : Reported ν p P κ δ)
    (W : Site → Word A m → ℝ) (v : Site) (ℓ : ℕ) :
    ∃ C, Check (fun x : Ω × a.State => energy ν P W v ℓ (a.input x.2) x.1) C := by
  obtain ⟨B,hB⟩ := (rung_centered h ℓ).bounded
  refine ⟨(∑ b, |W v b|) + ∑ _a : ↥(box m), B,?_,fun x => ?_⟩
  · refine measurable_from_prod_countable_left fun w => ?_
    let F (d : ↥(box m)) := carry L (child m v d) (rung P (level ν L (gen L)) ℓ) (unpack (a.input w))
    have hm (d) : Measurable (F d) :=
      ((rung_centered h ℓ).measurable _).comp (StatisticalMechanics.continuous_shift _).measurable
    have hs : Measurable (fun σ => ∑ d, F d σ) := Finset.measurable_fun_sum _ fun d _ => hm d
    exact (measurable_const (a := W v (a.input w v))).add hs
  · exact (abs_add_le _ _).trans (add_le_add
      (single_le_sum (f := fun b => |W v b|) (fun b _ => abs_nonneg _) (mem_univ _))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hB _ _)))

def readings (a : Volume ν A U m) (h : Reported ν p P κ δ)
    (W : Site → Word A m → ℝ) : a.Readings where
  value := value a P W
  zero _ _ := by simp [value]
  bound v r := by
    by_cases hr : 9 ≤ r
    · unfold value
      simp only [ite_eq_left hr]
      exact test a h W v (r/3)
    unfold value
    simp only [ite_eq_right hr]
    exact ⟨0,measurable_const,fun _ => abs_zero.le⟩

theorem reads (a : Volume ν A U m) (h : Reported ν p P κ δ)
    (W : Site → Word A m → ℝ) (v : Site) {ℓ : ℕ} (hl : 3 ≤ ℓ) (q : Ω × a.State) :
    (a.seed (readings a h W)).energy v (3*ℓ) q =
    energy ν P W v ℓ (a.input q.2) q.1 := by
  change value a P W _ _ _ = _
  rw [value,ite_eq_left (by omega : 9 ≤ 3*ℓ),Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading
end
