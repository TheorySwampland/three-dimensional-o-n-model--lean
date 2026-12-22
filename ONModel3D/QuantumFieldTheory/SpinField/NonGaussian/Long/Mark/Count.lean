module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Move

/-! Exchange the old and new endpoint sums on the same panel. The old endpoint still determines the event on a replacement word. -/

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

def test (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j : ℕ) (ω : Table)
    (f : ↥Λ → (↥Λ → ℝ) → ℝ≥0∞) :=
  ∑ d ∈ p.panel Λ, ∑' w, p.flag Subtype.val j ω d.val w * Marked.read G q a d (f d) w

def counts (p : Layer) (Λ : Finset Site) (j t : ℕ) (ω : Table) (y : Site) (w : List ↥Λ) :=
  ∑ d ∈ p.close Λ t y, p.flag Subtype.val j ω d.val w

def recount (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j t : ℕ) (ω : Table) :=
  ∑ z ∈ p.panel Λ, ∑' w, p.counts Λ j t ω z.val w * ordinary G q a z w

theorem test_one (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j : ℕ) (ω : Table) :
    p.test q a j ω 1 =
      ∑ d ∈ p.panel Λ, ∑' w, p.flag Subtype.val j ω d.val w * ordinary G q a d w := by
  simp only [test,Pi.one_apply,Marked.read_one]

theorem reverse_sum (p : Layer) (Λ : Finset Site) (t : ℕ) (f : ↥Λ → ↥Λ → ℝ≥0∞) :
    ∑ d ∈ p.panel Λ, ∑ z ∈ p.close Λ t d.val, f d z =
      ∑ z ∈ p.panel Λ, ∑ d ∈ p.close Λ t z.val, f d z := by
  simp only [close,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun d _ => ?_
  rw [dist_comm]

theorem recount_eq (p : Layer) (q : ↥Λ → ℝ) (a : ↥Λ) (j t : ℕ) (ω : Table) :
    p.recount q a j t ω = ∑ d ∈ p.panel Λ, ∑ z ∈ p.close Λ t d.val,
      ∑' w, p.flag Subtype.val j ω d.val w * ordinary G q a z w := by
  rw [recount,p.reverse_sum Λ t (fun d z =>
    ∑' w, p.flag Subtype.val j ω d.val w * ordinary G q a z w)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [counts,Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem flag_ite (hf : p.fine j) (hb : p.near j b) (ω : Table) (loc : I → Site) (w : List I)
    (v : ℝ≥0∞) : p.flag loc j ω b w * v = if p.passes loc j ω b w then v else 0 := by
  simp only [flag,event,Set.indicator,Set.mem_ofPred_eq,hf,hb,true_implies,true_and]
  split <;> simp

theorem Protected.count (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hf : p.fine j) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : Rate ν ρ M)
    (ω : Table) (a : ↥Λ) :
    p.test q a j ω (p.marked ν ρ c t ω) ≤
      ENNReal.ofReal (shiftCost M ρ u / p.size t^3) * p.recount q a j t ω := by
  rw [test,recount_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hb : p.near j d.val
  · have hm := h.move hν hB hq hb hρ hM hrate ω a
    simp only [Marked.screened,Finset.sum_singleton,Marked.read_one] at hm
    simp_rw [flag_ite hf hb]
    exact hm
  have hz (w : List ↥Λ) : p.flag Subtype.val j ω d.val w = 0 :=
    Set.indicator_of_notMem (fun he => hb (he hf).1) _
  simp [hz]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
