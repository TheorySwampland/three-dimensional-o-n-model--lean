module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Change
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mean

/-! The posterior means of a protocol of binary reports are linear on the products
of bounded readings, so the algebra of the tables applies to them, with and without a kept
event. The first two cumulants are the mean and the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series MeasureTheory Report
open Tensor (cumulant joint)

variable {Ω V W J : Type}

theorem LinearOn.sum {S : Type} (s : Finset S) {E : S → (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ}
    (h : ∀ k ∈ s, LinearOn (E k) Q) (z : ℝ) : LinearOn (fun F => (∑ k ∈ s, E k F) / z) Q := by
  intro I y t c
  change (∑ k ∈ s, E k _) / z = _
  rw [sum_congr rfl fun k hk => h k hk I y t c, sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_mul]; ring

variable [MeasurableSpace Ω] {K : ℕ} {P : Protocol W K} {q : W → Ω → ℝ} {μ : Measure Ω}
  {Q : V → Ω → ℝ} {B : ℝ}

open scoped Classical in
/-- The posterior mean with a weight. -/
theorem linearOn_weight (hq : Regular q μ) (hQ : ∀ x, AEStronglyMeasurable (Q x) μ)
    (hB : ∀ x ω, |Q x ω| ≤ B) {G : Record K → Ω → ℝ} (hG : ∀ ξ, Integrable (G ξ) μ) (k : ℕ)
    (ξ : Record K) : LinearOn (fun F => P.cond q μ k (fun ξ' ω => G ξ' ω * F ω) ξ) Q := by
  refine LinearOn.sum _ (E := fun ξ' F => ∫ ω, G ξ' ω * F ω * P.like q K ξ' ω ∂μ)
    (fun ξ' _ => ?_) _
  have h := linearOn_integral (P.integrable_mul hq K ξ' (hG ξ')) hQ hB 1
  simpa only [div_one, mul_right_comm] using h

/-- The posterior mean. -/
theorem linearOn_cond [IsFiniteMeasure μ] (hq : Regular q μ)
    (hQ : ∀ x, AEStronglyMeasurable (Q x) μ) (hB : ∀ x ω, |Q x ω| ≤ B) (k : ℕ) (ξ : Record K) :
    LinearOn (fun F => P.cond q μ k (fun _ => F) ξ) Q := by
  simpa only [one_mul] using linearOn_weight (P := P) (G := fun _ _ => 1) hq hQ hB
    (fun _ => integrable_const 1) k ξ

/-- The posterior mean under a kept event. -/
theorem linearOn_kept (hq : Regular q μ) (hQ : ∀ x, AEStronglyMeasurable (Q x) μ)
    (hB : ∀ x ω, |Q x ω| ≤ B) {G : Record K → Ω → ℝ} (hG : ∀ ξ, Integrable (G ξ) μ) (k : ℕ)
    (ξ : Record K) : LinearOn (fun F => P.kept q μ G k (fun _ => F) ξ) Q := by
  have h := LinearOn.sum (univ : Finset Unit) (fun _ _ => linearOn_weight (P := P) hq hQ hB hG k ξ)
    (P.cond q μ k G ξ)
  simp only [univ_unique, sum_singleton] at h
  exact h

theorem kept_one {G : Record K → Ω → ℝ} {k : ℕ} {ξ : Record K} (h : P.cond q μ k G ξ ≠ 0) :
    P.kept q μ G k (fun _ _ => 1) ξ = 1 := by
  simp only [Protocol.kept, mul_one]
  exact div_self h

variable [DecidableEq J] {E : (Ω → ℝ) → ℝ}

omit [MeasurableSpace Ω] in
theorem cumulant_single (h1 : E (fun _ => 1) = 1) (f : J → Ω → ℝ) (i : J) :
    cumulant E f {i} = E (f i) := by
  have h := congrArg (fun F : Series J ℝ => F {i}) (expo_cumulant h1 f)
  simp only [moment, prod_singleton] at h
  rw [← insert_empty_eq, expo_insert _ (notMem_empty i), Series.mul_empty, expo_empty, mul_one,
    slot_apply _ (notMem_empty i), insert_empty_eq] at h
  exact h

omit [MeasurableSpace Ω] in
/-- The second cumulant is the covariance. -/
theorem cumulant_pair (h1 : E (fun _ => 1) = 1) (f : J → Ω → ℝ) {i j : J} (h : i ≠ j) :
    cumulant E f {i, j} = (E fun ω => f i ω * f j ω) - E (f i) * E (f j) := by
  have e := congrArg (fun F : Series J ℝ => F {i, j}) (expo_cumulant h1 f)
  have n : i ∉ ({j} : Finset J) := by simpa using h
  simp only [moment, prod_pair h] at e
  have s (g : Finset J → ℝ) : ∑ S ∈ ({j} : Finset J).powerset, g S = g ∅ + g {j} := by
    rw [← insert_empty_eq j, sum_powerset_insert (notMem_empty j)]; simp
  rw [expo_insert _ n, Series.mul_apply, s,
    slot_apply _ (notMem_empty i), slot_apply _ n, sdiff_empty, Finset.sdiff_self, expo_empty,
    insert_empty_eq, congrArg (fun F : Series J ℝ => F {j}) (expo_cumulant h1 f)] at e
  simp only [moment, prod_singleton, cumul_apply] at e
  rw [cumulant_single h1 f i] at e
  linarith

omit [MeasurableSpace Ω] in
theorem joint_pair (h1 : E (fun _ => 1) = 1) (x : Fin 2 → V) :
    joint E Q x = (E fun ω => Q (x 0) ω * Q (x 1) ω) - E (Q (x 0)) * E (Q (x 1)) := by
  rw [joint, show (univ : Finset (Fin 2)) = {0, 1} from rfl]
  exact cumulant_pair h1 (fun i => Q (x i)) (by decide)

omit [MeasurableSpace Ω] in
theorem joint_single (h1 : E (fun _ => 1) = 1) (x : Fin 1 → V) : joint E Q x = E (Q (x 0)) := by
  rw [joint, show (univ : Finset (Fin 1)) = {0} from rfl]
  exact cumulant_single h1 (fun i => Q (x i)) 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
