module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

/-! Merge the local height profiles after integrating over the same
table of waves. The endpoint sum is over the original lattice
labels, including boundary points of the active set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open MeasureTheory NonGaussian
open Budget (Segment)
open NonGaussian.Height.Wave (Space)
open NonGaussian.Bridge (tested)
open Weak (erase)
open scoped ENNReal Classical

variable {I Ω R : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem combine [Fintype R] (T : Finset I) (T' : R → Finset I)
    (B : I → List I → ℝ≥0∞) (W : I → List I → Ω → ℝ≥0∞)
    (W' : R → I → List I → Ω → ℝ≥0∞)
    (hc : ∀ i ∈ T, ∃ r, i ∈ T' r ∧ ∀ w ω, W i w ω = W' r i w ω) :
    NonGaussian.Height.total μ T B W ≤ ∑ r, NonGaussian.Height.total μ (T' r) B (W' r) := by
  let f (r : R) (i : I) := ∑' w, (∫⁻ ω, W' r i w ω ∂μ) * B i w
  have hh (i : I) (hi : i ∈ T) :
      (∑' w, (∫⁻ ω, W i w ω ∂μ) * B i w) ≤
        ∑ r, if i ∈ T' r then f r i else 0 := by
    obtain ⟨r,hr,he⟩ := hc i hi
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ)
      (f := fun r => if i ∈ T' r then f r i else 0) (fun _ _ => zero_le) (Finset.mem_univ r))
    simp only [ite_eq_left hr,show W i = W' r i from funext fun w => funext (he w),f,le_refl]
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (show T.filter (· ∈ T' r) ⊆ T' r from fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun _ _ _ => zero_le)

theorem select [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) {Y : Ω → ℝ≥0∞}
    (h : (∫⁻ ω, Y ω ∂μ) ≤ ENNReal.ofReal D) :
    ∃ ω, Y ω ≤ ENNReal.ofReal (2*D) := by
  by_contra! hbad
  have hlt : ENNReal.ofReal D < ENNReal.ofReal (2*D) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hD])
  apply hlt.not_ge
  exact le_trans (by simpa using
    (lintegral_mono (μ := μ) (f := fun _ => ENNReal.ofReal (2*D)) (g := Y)
      (fun ω => (hbad ω).le))) h

variable {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (W : Bridge.Graph (Option I) E) (Q : Option I → ℝ) (x : I) (P : Site → I)
    {s : ℕ} {Z : Set Site} {loc : Option I → Site} {a K A : ℝ} {J : List Segment}
    {F G : Segment → Ω → Space → ℝ}

def ends (s : ℕ) (Z : Set Site) :=
  ((box (3*s)).filter (· ∈ Z)).image (some ∘ P)

def amount (s : ℕ) (Z : Set Site) (loc : Option I → Site)
    (a K A : ℝ) (J : List Segment) (F G : Segment → Ω → Space → ℝ) (ω : Ω) :=
  ∑ i ∈ box (3*s), tested W (erase*Q) (some x) (some (P i))
    (prices Z loc P a K A J F G ω i)

theorem amount_integral (hp : ∀ i ∈ box (3*s), loc (some (P i)) = i)
    (hF : ∀ e ∈ J, ∀ y, Measurable fun ω => F e ω y)
    (hG : ∀ e ∈ J, ∀ y, Measurable fun ω => G e ω y) :
    (∫⁻ ω, amount W Q x P s Z loc a K A J F G ω ∂μ) =
      NonGaussian.Height.total μ (ends P s Z) (Bridge.ordinary W (erase*Q) (some x))
        (NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F G)) := by
  have hinj : Set.InjOn (some ∘ P) (((box (3*s)).filter (· ∈ Z) : Finset Site) : Set Site) := by
    intro i hi j hj he
    exact (hp i (Finset.mem_filter.mp hi).1).symm.trans ((congrArg loc he).trans
      (hp j (Finset.mem_filter.mp hj).1))
  rw [NonGaussian.Height.total_eq_lintegral (fun i _ w =>
    NonGaussian.Height.measurable_weight fun e he =>
      NonGaussian.Height.measurableSet_test (hF e he) (hG e he) i w)]
  apply lintegral_congr
  intro ω
  rw [amount,ends,Finset.sum_image hinj,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Z
  · simp only [prices,hi,ite_true,tested,Function.comp_apply]
  · simp [prices,hi,tested]

theorem some_table [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (hp : ∀ i ∈ box (3*s), loc (some (P i)) = i)
    (hF : ∀ e ∈ J, ∀ y, Measurable fun ω => F e ω y)
    (hG : ∀ e ∈ J, ∀ y, Measurable fun ω => G e ω y)
    (h : NonGaussian.Height.total μ (ends P s Z) (Bridge.ordinary W (erase*Q) (some x))
        (NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F G)) ≤ ENNReal.ofReal D) :
    ∃ ω, amount W Q x P s Z loc a K A J F G ω ≤ ENNReal.ofReal (2*D) :=
  select hD ((amount_integral W Q x P hp hF hG).trans_le h)

theorem charts [Fintype R] (parts : R → Set Site)
    (V : R → Option I → List (Option I) → Ω → ℝ≥0∞) {U : ℝ≥0∞}
    (hc : ∀ i ∈ box (3*s), i ∈ Z → ∃ r, i ∈ parts r ∧
      ∀ w ω, NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F G) (some (P i)) w ω = V r (some (P i)) w ω)
    (hu : ∀ r, NonGaussian.Height.total μ (ends P s (parts r)) (Bridge.ordinary W (erase*Q) (some x)) (V r) ≤ U) :
    NonGaussian.Height.total μ (ends P s Z) (Bridge.ordinary W (erase*Q) (some x)) (NonGaussian.Height.weight a J (NonGaussian.Height.test loc K A F G)) ≤
      (Fintype.card R : ℝ≥0∞) * U := by
  refine le_trans (combine _ (fun r => ends P s (parts r)) _ _ V ?_) ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hb,hz⟩ := Finset.mem_filter.mp hi
    obtain ⟨r,hr,he⟩ := hc i hb hz
    exact ⟨r,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hb,hr⟩,rfl⟩,he⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => hu r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
