module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
import Mathlib.Tactic.Positivity

/-! Bounded functions of the spins and of finitely many letters give
vectors of the letter law. Projection to the letters of a box is the
mean in the posterior of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert event measurable_event mark)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Spin (joint cond)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L n : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}
    {H G : (Site → A) → Ω → ℝ}

theorem lpNorm_power {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {k : ℕ} (hk : 0 < k) : lpNorm f k μ ^ k = ∫ x, |f x|^k ∂μ := by
  have hk' : ((k:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hk' (ENNReal.natCast_ne_top k) hf,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => by positivity) hk.ne'

/-- A bounded function of the spins and of the letters in a box. -/
structure Local (n : ℕ) (H : (Site → A) → Ω → ℝ) : Prop where
  letters : ∀ {w w' : Site → A}, (∀ i ∈ box n, w i = w' i) → H w = H w'
  measurable : ∀ w, Measurable (H w)
  bounded : ∃ B, ∀ w σ, |H w σ| ≤ B

def lift (H : (Site → A) → Ω → ℝ) (q : Ω × (Site → A)) : ℝ := H q.2 q.1

/-- The mean of the function when the letters in the box are known. -/
def mean (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (n : ℕ) (H : (Site → A) → Ω → ℝ)
    (y : Word A n) : ℝ := ∫ σ, H (extend y) σ ∂P.posterior ν n y

namespace Local

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem mono {m : ℕ} (h : Local m H) (hm : m ≤ n) : Local n H :=
  ⟨fun hw => h.letters fun i hi => hw i (Critical.Cut.box_subset hm hi),h.measurable,h.bounded⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem add (h : Local n H) (g : Local n G) : Local n fun w σ => H w σ + G w σ := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨C,hC⟩ := g.bounded
  exact ⟨fun hw => by rw [h.letters hw,g.letters hw],fun w => (h.measurable w).add (g.measurable w),
    B+C,fun w σ => (abs_add_le _ _).trans (add_le_add (hB w σ) (hC w σ))⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem const_mul (h : Local n H) (a : ℝ) : Local n fun w σ => a * H w σ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨fun hw => by rw [h.letters hw],fun w => (h.measurable w).const_mul a,
    |a| * B,fun w σ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hB w σ) (abs_nonneg a))⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sub (h : Local n H) (g : Local n G) : Local n fun w σ => H w σ - G w σ := by
  have hh := h.add (g.const_mul (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg] using hh

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sum {I : Type*} (s : Finset I) {F : I → (Site → A) → Ω → ℝ} (h : ∀ i ∈ s, Local n (F i)) :
    Local n fun w σ => ∑ i ∈ s, F i w σ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => rfl,fun _ => measurable_const,0,fun _ _ => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem eq_lift (h : Local n H) (q : Ω × (Site → A)) :
    H (extend ((box n).restrict q.2)) q.1 = lift H q := by
  have he : H (extend ((box n).restrict (π := fun _ => A) q.2)) = H q.2 :=
    h.letters fun i hi => dite_eq_left hi
  exact congrFun he q.1

theorem word_test (h : Local n H) : ∃ B, Test (fun q : Word A n × Ω => H (extend q.1) q.2) B := by
  obtain ⟨B,hB⟩ := h.bounded
  exact ⟨B,measurable_from_prod_countable_right fun y => h.measurable (extend y),fun q => hB _ _⟩

theorem test (h : Local n H) : ∃ B, Test (lift H) B := by
  obtain ⟨B,hB⟩ := h.word_test
  have hh := hB.comp (measurable_reading n)
  rw [show (fun q : Word A n × Ω => H (extend q.1) q.2) ∘
    (fun q : Ω × (Site → A) => ((box n).restrict (π := fun _ => A) q.2,q.1)) = lift H from
      funext h.eq_lift] at hh
  exact ⟨B,hh⟩

theorem memLp (h : Local n H) (μ : Measure (Ω × (Site → A))) [IsFiniteMeasure μ] (k : ℝ≥0∞) :
    MemLp (lift H) k μ := by
  obtain ⟨B,hB⟩ := h.test
  exact MemLp.of_bound hB.1.aestronglyMeasurable B (.of_forall hB.2)

end Local

namespace Reported

variable (h : Reported ν p P κ δ)
include h

/-- The conditional expectation given all letters. -/
def vector (H : (Site → A) → Ω → ℝ) : Hilbert p :=
  cond h.draw (if hm : MemLp (lift H) 2 (joint (reader P) ν) then hm.toLp _ else 0)

theorem vector_eq (hH : Local n H) : h.vector H = cond h.draw ((hH.memLp _ 2).toLp (lift H)) := by
  rw [vector,dite_eq_left (hH.memLp _ 2)]

theorem vector_add (hH : Local n H) (hG : Local n G) :
    h.vector (fun w σ => H w σ + G w σ) = h.vector H + h.vector G := by
  rw [h.vector_eq hH,h.vector_eq hG,h.vector_eq (hH.add hG),← map_add]
  exact congrArg _ (MemLp.toLp_add _ _)

theorem vector_mul (hH : Local n H) (a : ℝ) :
    h.vector (fun w σ => a * H w σ) = a • h.vector H := by
  rw [h.vector_eq hH,h.vector_eq (hH.const_mul a),← map_smul]
  exact congrArg _ (MemLp.toLp_const_smul a _)

theorem vector_sub (hH : Local n H) (hG : Local n G) :
    h.vector (fun w σ => H w σ - G w σ) = h.vector H - h.vector G := by
  rw [h.vector_eq hH,h.vector_eq hG,h.vector_eq (hH.sub hG),← map_sub]
  exact congrArg _ (MemLp.toLp_sub _ _)

theorem vector_sum {I : Type*} (s : Finset I) {F : I → (Site → A) → Ω → ℝ}
    (hF : ∀ i ∈ s, Local n (F i)) :
    h.vector (fun w σ => ∑ i ∈ s, F i w σ) = ∑ i ∈ s, h.vector (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h₀ : Local n fun (_ : Site → A) (_ : Ω) => (0:ℝ) := Local.sum ∅ (F := F) (by simp)
    simpa using h.vector_mul h₀ 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [h.vector_add (hF i (Finset.mem_insert_self i s))
      (Local.sum s fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

/-- No moment increases. -/
theorem vector_moment (hH : Local n H) {k : ℕ} (hk : 0 < k) :
    MemLp (h.vector H) k p.toMeasure ∧
      lpNorm (h.vector H) k p.toMeasure ^ k ≤ ∫ q, |lift H q|^k ∂joint (reader P) ν := by
  have h₁ : eLpNorm (h.vector H) k p.toMeasure ≤ eLpNorm (lift H) k (joint (reader P) ν) := by
    rw [h.vector_eq hH]
    refine (Spin.cond_moment h.draw _ (by exact_mod_cast hk)).trans_eq ?_
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp _)
  have h₂ := hH.memLp (joint (reader P) ν) k
  refine ⟨h₁.trans_lt h₂,?_⟩
  rw [← lpNorm_power h₂.aestronglyMeasurable hk,← toReal_eLpNorm,← toReal_eLpNorm]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono h₂.ne h₁) k

end Reported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
