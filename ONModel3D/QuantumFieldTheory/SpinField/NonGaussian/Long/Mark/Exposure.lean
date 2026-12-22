module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Penalty

/-! The cone potential is centered at the terminal vertex and charged to the actual time spent on each shell. It uses the old direction at the parent entrance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

open Bridge Bridge.Prediction Threshold
open Relative (points duration duration_pos)
open Relative.Probe (frame points_in lifted_points)
open NearLeg (width width_pos)
open Local (corner mem_block tile_near)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℕ}
    {Λ : Finset Site} {q r : ↥Λ → ℝ} {a d g : ↥Λ} {ρ M : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Qualification (amplitude_pos)
variable {ℓ : ℕ} {V U ε : ℝ} {W : Table → ℝ≥0∞}

def exposure (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : ↥Λ) (r : ↥Λ → ℝ) :=
  ∑ i ∈ Finset.Ico ℓ (j+1),
    V * Marked.unitTime (p.shell Λ c (j-i) ω d.val) (unit ν p.s.v (j-i)) r

def damping (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : ↥Λ) (r : ↥Λ → ℝ) :=
  ENNReal.ofReal (Real.exp (-p.exposure ν V c j ℓ ω d r))

def localEnds (p : Layer) (Λ : Finset Site) :=
  (p.panel Λ).filter (fun d => p.near 0 d.val)

def survival (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (q : ↥Λ → ℝ) (a : ↥Λ) (ω : Table) :=
  ∑ d ∈ p.localEnds Λ, Marked.total G q a d (p.damping ν V c j ℓ ω d)

theorem measurable_damping (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : ↥Λ) : Measurable (p.damping ν V c j ℓ ω d) := by
  have he : Measurable (p.exposure ν V c j ℓ ω d) :=
    Finset.measurable_sum _ fun i _ => (Marked.measurable_unitTime _ _).const_mul _
  exact he.neg.exp.ennreal_ofReal

theorem survival_law (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (V c : ℝ)
    (j ℓ : ℕ) (q : ↥Λ → ℝ) (a : ↥Λ) (ω : Table) :
    p.survival ν V c j ℓ q a ω =
      ∑ d ∈ p.localEnds Λ, ∫⁻ h, p.damping ν V c j ℓ ω d (h 0) ∂Marked.law G q a d :=
  Finset.sum_congr rfl fun _ _ => Marked.law_total _ _ _ _ (p.measurable_damping ..)

theorem penalty (p : Layer) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (j ℓ : ℕ) (ω : Table) (d : ↥Λ) (r : ↥Λ → ℝ) :
    1 ≤ p.damping ν V c j ℓ ω d r +
      ∑ i ∈ Finset.Ico ℓ (j+1),
        ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) * p.marked ν ρ c (j-i) ω d r := by
  unfold damping exposure
  refine (Marked.exp_charge _ _).trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  rw [marked,← ENNReal.ofReal_mul (fee_nonneg hν hV ..)]
  congr 1
  have hd := duration_pos hν ρ (p.s.v-(j-i))
  unfold Marked.unitTime fee index
  field_simp

theorem pay_word (p : Layer) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (j ℓ : ℕ) (ω : Table) (q : ↥Λ → ℝ) (a d : ↥Λ) (v : List ↥Λ) :
    ordinary G q a d v ≤ Marked.read G q a d (p.damping ν V c j ℓ ω d) v +
      ∑ i ∈ Finset.Ico ℓ (j+1), ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) *
        Marked.read G q a d (p.marked ν ρ c (j-i) ω d) v :=
  Marked.pay G q a d (p.measurable_damping ..)
    (fun _ _ => (Marked.measurable_unitTime _ _).ennreal_ofReal) (p.penalty hν hV ρ c j ℓ ω d) v

theorem flag_outside (hf : p.fine j) (hd : ¬p.near 0 b) (ω : Table) (loc : I → Site)
    (v : List I) : p.flag loc j ω b v = 0 := by
  apply Set.indicator_of_notMem
  intro he
  exact hd ((he hf).1.mono (add_le_add le_rfl (p.size_le _)))

theorem pay_flag (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (q : ↥Λ → ℝ) (a d : ↥Λ) (v : List ↥Λ) :
    p.flag Subtype.val j ω d.val v * ordinary G q a d v ≤
      (if p.near 0 d.val then Marked.read G q a d (p.damping ν V c j ℓ ω d) v else 0) +
      ∑ i ∈ Finset.Ico ℓ (j+1), ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) *
        (p.flag Subtype.val j ω d.val v * Marked.read G q a d (p.marked ν ρ c (j-i) ω d) v) := by
  by_cases he : p.near 0 d.val
  · rw [ite_eq_left he]
    refine (mul_le_mul_right (p.pay_word hν hV ρ c j ℓ ω q a d v) _).trans ?_
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (mul_le_of_le_one_left zero_le (p.flag_le ..))
      (Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le)
  rw [flag_outside hf he,zero_mul]
  exact zero_le

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
