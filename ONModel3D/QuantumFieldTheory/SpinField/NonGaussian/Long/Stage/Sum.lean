module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Definition

/-! Positive linearity at actual parent entrances. Only visited histories are compared, and every site in the stopping box still has its initial squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

abbrev Known (f : z.Reading) :=
  ∀ x e, Measurable fun t : Bridge.History ↥Λ => f x e (t 0)

def Fresh (z : Stage Λ) (x : ↥Λ) (q : ↥Λ → ℝ) :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ i, z.hit x i → q i = 1

variable {f g : z.Reading}

theorem sum_le (h : ∀ x ∈ z.ends, ∀ e q, z.Fresh x q → f x e q ≤ g x e q) :
    z.sum f ≤ z.sum g := by
  refine Finset.sum_le_sum fun i _ => tsum_le_tsum fun e => ?_
  exact arrival_mono G (q := 1) (by exact zero_le_one)
    fun t ht ht' hu => h _ (pick_mem i) e (t 0)
      ⟨ht,ht',fun j hj => hu j (fun hm => e.property.2.1 j hm hj)⟩

theorem Known.add (hf : Known f) (hg : Known g) :
    Known (z := z) (fun x e q => f x e q + g x e q) :=
  fun x e => (hf x e).add (hg x e)

theorem Known.smul (hf : Known f) (r : ℝ≥0∞) :
    Known (z := z) (fun x e q => r * f x e q) :=
  fun x e => (hf x e).const_mul r

theorem sum_scale (hf : Known f) (r : ℝ≥0∞) :
    z.sum (fun x e q => r * f x e q) = r * z.sum f := by
  rw [sum,sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCell,atCell,← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => arrival_const_mul G _ _ _ _ r (hf _ e)

theorem sum_add (hf : Known f) (g : z.Reading) :
    z.sum (fun x e q => f x e q + g x e q) = z.sum f + z.sum g := by
  rw [sum,sum,sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCell,atCell,atCell,← tsum_add]
  refine tsum_congr fun e => ?_
  have hm : Measurable (fun t : Bridge.History ↥Λ =>
      f (z.pick i) e (t 0) * ENNReal.ofReal (vacuum G (t 0))) :=
    (hf _ e).mul (((continuous_vacuum G).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
  unfold arrival
  split
  · simp only [add_mul,run_add G _ _ hm,ENNReal.div_eq_inv_mul,mul_add]
  · rw [zero_add]

theorem sum_fin {ι : Type} {F : ι → z.Reading}
    (hF : ∀ i, Known (F i)) (T : Finset ι) :
    z.sum (fun x e q => ∑ i ∈ T, F i x e q) = ∑ i ∈ T, z.sum (F i) := by
  simp only [sum,atCell]
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact tsum_congr fun e => arrival_sum G T 1 z.start e.val.2 e.val.1
    (F := fun k t => F k (z.pick i) e (t 0)) (fun k => hF k _ e)

theorem known_start (z : Stage Λ) : Known z.startRow :=
  fun x e => (row_measurable G e.val.2 (z.parentSet x) 1).const_mul _

theorem Valid.pass_eq (hz : z.Valid) (x : ↥Λ) (e : z.Ticket x) (q : ↥Λ → ℝ) (j : ℕ) :
    z.passRow j x e q = row G q e.val.2 ((z.layer x).panel Λ)
      (fun b w => ∫⁻ ω, z.prior x e ω * (z.layer x).flag Subtype.val j ω b.val w ∂law) := by
  rw [passRow,Layer.tested]
  simp_rw [Layer.test_one]
  exact Layer.weigh (f := fun b w ω => (z.layer x).flag Subtype.val j ω b.val w)
    (hz.old x e).1 (fun b w => (z.layer x).flag_measurable Subtype.val j b.val w) _ _ _

theorem Valid.known_pass (hz : z.Valid) (j : ℕ) : Known (z.passRow j) := by
  intro x e
  simp_rw [hz.pass_eq]
  exact row_measurable G _ _ _

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
