module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Moment.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box

/-! Free boundary passage with a fixed observation cube. The same
magnetic normalization is used on both sides of the marked first
moment estimate and in the mass of the same-sign pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def connection (Λ : Finset Site) (a c b d : Site) : ℝ :=
  let G := Bridge.freeResponse Threshold.betaChi_pos.le Λ
  (G a b * G c d + G a d * G c b -
    Bridge.fourPoint (XY.freeLaw betaChi Λ) a c b d) / 2

def eventMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (Λ : Finset Site) : ℝ :=
  (∑ a ∈ box R, ∑ c ∈ box R, ∑ b ∈ box R, ∑ d ∈ box R, connection Λ a c b d) /
    Charge.variance ν R ^ 2

def markedMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (Λ : Finset Site) : ℝ :=
  (∑ x ∈ box R, rawFusion (XY.freeLaw betaChi Λ) R x ^ 2) / Charge.variance ν R ^ 2

theorem markedMass_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (Λ : Finset Site) : 0 ≤ markedMass ν R Λ := by
  unfold markedMass
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem tendsto_connection (hν : IsFreeBoundaryState betaChi ν) (a c b d : Site) :
    Tendsto (fun n => connection (box n) a c b d) atTop
      (𝓝 (Bridge.deficit ν a c b d / 2)) := by
  rw [free_unique hν Threshold.free_at_chi]
  have hp := Bridge.tendsto_freeResponse Threshold.betaChi_pos.le eventually_subset_box
  have hf := Bridge.tendsto_fourPoint Threshold.betaChi_pos.le eventually_subset_box a c b d
  exact ((((hp a b).mul (hp c d)).add ((hp a d).mul (hp c b))).sub hf).div_const 2

theorem tendsto_eventMass (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    Tendsto (fun n => eventMass ν R (box n)) atTop (𝓝 (Charge.gap ν R)) := by
  have ht := tendsto_finsetSum (box R) fun a _ =>
    tendsto_finsetSum (box R) fun c _ => tendsto_finsetSum (box R) fun b _ =>
      tendsto_finsetSum (box R) fun d _ => tendsto_connection hν a c b d
  have hv := Charge.variance_pos hν R
  simp only [← Finset.sum_div, Charge.sum_deficit hν] at ht
  unfold eventMass
  rw [Charge.gap, Charge.integral_window_fourth hν]
  convert ht.div_const (Charge.variance ν R ^ 2) using 2
  field_simp

theorem tendsto_markedMass (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    Tendsto (fun n => markedMass ν R (box n)) atTop (𝓝 (Charge.overlap ν R)) := by
  have hx (x : Site) :
      Tendsto (fun n => rawFusion (XY.freeLaw betaChi (box n)) R x)
        atTop (𝓝 (rawFusion ν R x)) := by
    rw [free_unique hν Threshold.free_at_chi]
    exact tendsto_finsetSum (box R) fun a _ => tendsto_finsetSum (box R) fun c _ =>
      Bridge.tendsto_fourPoint Threshold.betaChi_pos.le eventually_subset_box a c x x
  simp only [Charge.overlap, fusion_eq_div hν, div_pow, ← Finset.sum_div]
  exact (tendsto_finsetSum (box R) fun x _ => (hx x).pow 2).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
