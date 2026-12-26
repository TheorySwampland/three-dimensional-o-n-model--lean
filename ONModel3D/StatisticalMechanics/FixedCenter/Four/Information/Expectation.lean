module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! Linear expectations on continuous readings. They will be used for the lattice law,
the posterior at a fixed record and the posterior after an additional finite experiment.
The pointwise statements need no exceptional sets of records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

open MeasureTheory Moderate.Record

structure Expectation (Ω : Type) [TopologicalSpace Ω] where
  val : (Ω → ℝ) → ℝ
  map_const : ∀ c, val (fun _ => c) = c
  map_add : ∀ {F G}, Continuous F → Continuous G →
    val (fun x => F x + G x) = val F + val G
  map_mul : ∀ (c : ℝ) {F}, Continuous F → val (fun x => c * F x) = c * val F
  map_pos : ∀ {F}, Continuous F → (∀ x, 0 < F x) → 0 < val F
  map_le : ∀ {F G}, Continuous F → Continuous G → (∀ x, F x ≤ G x) → val F ≤ val G

namespace Expectation

variable {Ω : Type} [TopologicalSpace Ω] (E : Expectation Ω) {F G : Ω → ℝ}

instance : CoeFun (Expectation Ω) (fun _ => (Ω → ℝ) → ℝ) := ⟨val⟩

def prior [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] : Expectation Ω where
  val F := ∫ ω, F ω ∂ν
  map_const c := by simp
  map_add hF hG := integral_add (integrable_continuous hF) (integrable_continuous hG)
  map_mul c {_} _ := integral_const_mul c _
  map_pos {F} hF hp := by
    refine (integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
      (integrable_continuous hF)).mpr ?_
    have hs : Function.support F = Set.univ := Set.eq_univ_of_forall fun x => (hp x).ne'
    rw [hs, measure_univ]
    exact one_pos
  map_le hF hG h := integral_mono (integrable_continuous hF) (integrable_continuous hG) h

theorem const (c : ℝ) : E (fun _ => c) = c := E.map_const c

theorem add (hF : Continuous F) (hG : Continuous G) :
    E (fun x => F x + G x) = E F + E G := E.map_add hF hG

theorem mul (c : ℝ) (hF : Continuous F) : E (fun x => c * F x) = c * E F :=
  E.map_mul c hF

theorem sub (hF : Continuous F) (hG : Continuous G) :
    E (fun x => F x - G x) = E F - E G := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (E.add hF (hG.const_mul (-1))).trans (congrArg (E F + ·) (E.mul (-1) hG))

theorem pos (hF : Continuous F) (hp : ∀ x, 0 < F x) : 0 < E F := E.map_pos hF hp

theorem mono (hF : Continuous F) (hG : Continuous G) (h : ∀ x, F x ≤ G x) : E F ≤ E G :=
  E.map_le hF hG h

theorem le_const (hF : Continuous F) {c : ℝ} (h : ∀ x, F x ≤ c) : E F ≤ c :=
  (E.mono hF continuous_const h).trans_eq (E.const c)

theorem const_le (hF : Continuous F) {c : ℝ} (h : ∀ x, c ≤ F x) : c ≤ E F :=
  (E.const c).symm.trans_le (E.mono continuous_const hF h)

theorem abs_le (hF : Continuous F) {c : ℝ} (h : ∀ x, |F x| ≤ c) : |E F| ≤ c := by
  exact _root_.abs_le.mpr ⟨E.const_le hF fun x => (_root_.abs_le.mp (h x)).1,
    E.le_const hF fun x => (_root_.abs_le.mp (h x)).2⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, Continuous (f i)) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, E.const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [E.add (hf i) (continuous_finsetSum _ fun j _ => hf j), ih]

theorem square (hF : Continuous F) : E F ^ 2 ≤ E (fun x => F x ^ 2) := by
  have ht (x : Ω) : 2 * E F * F x - E F ^ 2 ≤ F x ^ 2 := by nlinarith [sq_nonneg (F x - E F)]
  have h : E (fun x => 2 * E F * F x - E F ^ 2) ≤ E (fun x => F x ^ 2) :=
    E.mono ((hF.const_mul (2 * E F)).sub continuous_const) (hF.pow 2) ht
  rw [E.sub (hF.const_mul _) continuous_const, E.const, E.mul _ hF] at h
  linarith

theorem exp (hF : Continuous F) : Real.exp (E F) ≤ E (fun x => Real.exp (F x)) := by
  have ht (x : Ω) : Real.exp (E F) * (F x - E F + 1) ≤ Real.exp (F x) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  have h : E (fun x => Real.exp (E F) * (F x - E F + 1)) ≤ E (fun x => Real.exp (F x)) :=
    E.mono (((hF.sub continuous_const).add continuous_const).const_mul _) hF.rexp ht
  rw [E.mul _ (F := fun x => F x - E F + 1) ((hF.sub continuous_const).add continuous_const),
    E.add (F := fun x => F x - E F) (hF.sub continuous_const) continuous_const,
    E.sub hF continuous_const,
    E.const, E.const, sub_self, zero_add, mul_one] at h
  exact h

/-- The posterior associated with a positive likelihood. -/
def tilt (F : Ω → ℝ) (hF : Continuous F) (hp : ∀ x, 0 < F x) : Expectation Ω where
  val G := E (fun x => F x * G x) / E F
  map_const c := by
    have hn := (E.pos hF hp).ne'
    simp only [mul_comm (F _) c, E.mul c hF, mul_div_cancel_right₀ _ hn]
  map_add {G H} hG hH := by
    simp only [mul_add]
    rw [E.add (F := fun x => F x * G x) (G := fun x => F x * H x) (hF.mul hG) (hF.mul hH), add_div]
  map_mul c {G} hG := by
    simp only [mul_left_comm (F _) c]
    rw [E.mul c (F := fun x => F x * G x) (hF.mul hG), mul_div_assoc]
  map_pos hG hG' :=
    div_pos (E.pos (hF.mul hG) fun x => mul_pos (hp x) (hG' x)) (E.pos hF hp)
  map_le hG hH h := div_le_div_of_nonneg_right
    (E.mono (hF.mul hG) (hF.mul hH) fun x => mul_le_mul_of_nonneg_left (h x) (hp x).le)
      (E.pos hF hp).le

end Expectation

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
