module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Event
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Compare

/-! A set chosen after a prefix, with at most n sites. When the set is small its
marks are linearised at a high moment; otherwise they are part of the marks of the
whole path, weighted by the event that the set is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {σ τ : I → ℝ≥0∞} {l : List (I → ℝ≥0∞)}

open scoped Classical in
/-- The number of sites of a set chosen from the radii. -/
def count (P : (I → ℝ) → Set I) (r : I → ℝ) : ℕ := (Finset.univ.filter fun y => y ∈ P r).card

open scoped Classical in
/-- The event that the chosen set has more than n sites. -/
def crowd (P : (I → ℝ) → Set I) (n : ℕ) : Reading I := fun r => if n < count P r then 1 else 0

omit [DecidableEq I] in
theorem measurable_count {P : (I → ℝ) → Set I} (hP : Seen P) :
    Measurable fun r => (count P r : ℝ) := by
  classical
  simp only [count,Finset.card_filter,Nat.cast_sum]
  refine Finset.measurable_sum _ fun y _ => ?_
  have : (fun r : I → ℝ => ((if y ∈ P r then 1 else 0 : ℕ):ℝ)) = fun r => if y ∈ P r then (1:ℝ) else 0 := by
    funext r
    split_ifs <;> simp
  rw [this]
  exact Measurable.ite (hP y) measurable_const measurable_const

omit [DecidableEq I] in
theorem measurable_crowd {P : (I → ℝ) → Set I} (hP : Seen P) (n : ℕ) : Measurable (crowd P n) := by
  classical
  have hs : MeasurableSet {r | (n:ℝ) < (count P r : ℝ)} :=
    measurableSet_lt measurable_const (measurable_count hP)
  have : crowd P n = fun r => if (n:ℝ) < (count P r : ℝ) then 1 else 0 := by
    funext r
    simp only [crowd,Nat.cast_lt]
  rw [this]
  exact Measurable.ite hs measurable_const measurable_const

omit [DecidableEq I] in
theorem crowd_le (P : (I → ℝ) → Set I) (n : ℕ) (r : I → ℝ) : crowd P n r ≤ 1 := by
  classical
  unfold crowd
  split_ifs <;> simp

omit [DecidableEq I] in
theorem indicator_beat (P : Set I) (φ : I → ℝ) (u : I) (r : I → ℝ) :
    ∑ y, P.indicator (fun y => ENNReal.ofReal (φ y) * beat g τ u y r) y =
      ∑ y, ENNReal.ofReal (P.indicator φ y) * beat g τ u y r := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ P
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,ENNReal.ofReal_zero,zero_mul]

/-- The marks on a set chosen after a prefix, split at n sites. -/
theorem piece (hq : 0 ≤ q) (hq₁ : q ≤ 1) {P : (I → ℝ) → Set I} (hP : Seen P) (n : ℕ)
    {φ : I → ℝ} (hφ : 0 ≤ φ) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {Φ : I → Reading I} (hΦ : ∀ u, Measurable (Φ u))
    (h : ∀ u r, 0 ≤ r → r ≤ q → count P r ≤ n → ∑ b, τ b * ENNReal.ofReal (∑ t : Fin m → I,
      (∏ j, (P r).indicator φ (t j)) * ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
        ∂Marked.law g r u b) ≤ Φ u r)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    mass g σ l (fun u r => ∑ y, (P r).indicator (fun y => ENNReal.ofReal (φ y) * beat g τ u y r) y) q ≤
      ENNReal.ofReal ε * load g σ l τ q + ENNReal.ofReal (ε^(m-1))⁻¹ * mass g σ l Φ q +
        (c * mass g σ l (fun u r => crowd P n r * leg g τ u r) q +
          c⁻¹ * final g σ l τ (fun s => lag (fun y => ENNReal.ofReal (φ y)) q s *
            lag (fun y => ENNReal.ofReal (φ y)) q s) q) := by
  classical
  set ψ : I → ℝ≥0∞ := fun y => ENNReal.ofReal (φ y)
  have hZ := measurable_Z g
  have hX : Measurable (lag ψ q) := measurable_lag ψ q
  have hpt (u : I) (r : I → ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) :
      ∑ y, (P r).indicator (fun y => ENNReal.ofReal (φ y) * beat g τ u y r) y ≤
        ENNReal.ofReal ε * leg g τ u r + ENNReal.ofReal (ε^(m-1))⁻¹ * Φ u r +
          crowd P n r * (stop g τ (fun s => lag ψ q s * Z g s) u r / Z g r) := by
    by_cases hn : count P r ≤ n
    · have ho : crowd P n r = 0 := by simp [crowd,not_lt.mpr hn]
      rw [ho,zero_mul,add_zero,indicator_beat g]
      have hw : 0 ≤ (P r).indicator φ := fun y => Set.indicator_nonneg (fun y _ => hφ y) y
      refine (beat_linear g hr (hrq.trans hq₁) _ hw τ u hε hm).trans (add_le_add le_rfl ?_)
      exact mul_le_mul' le_rfl (h u r hr hrq hn)
    · have ho : crowd P n r = 1 := by simp [crowd,not_le.mp hn]
      rw [ho,one_mul]
      refine le_add_left ?_
      have h₁ : ∑ y, (P r).indicator (fun y => ENNReal.ofReal (φ y) * beat g τ u y r) y ≤
          ∑ y, ψ y * beat g τ u y r :=
        Finset.sum_le_sum fun y _ => Set.indicator_le_self _ _ y
      refine h₁.trans ?_
      rw [ENNReal.le_div_iff_mul_le (.inl (Z_pos g r).ne') (.inl (Z_top g r))]
      exact beat_lag g hr hrq ψ τ u
  refine (mass_mono g hq fun u r hr hrq => hpt u r hr hrq).trans ?_
  have hm₁ (u : I) : Measurable fun r => ENNReal.ofReal ε * leg g τ u r :=
    (measurable_leg g τ u).const_mul _
  have hm₂ (u : I) : Measurable fun r => ENNReal.ofReal ε * leg g τ u r +
      ENNReal.ofReal (ε^(m-1))⁻¹ * Φ u r := (hm₁ u).add ((hΦ u).const_mul _)
  rw [mass_add g hm₂,mass_add g hm₁,mass_scale g (measurable_leg g τ) ,mass_scale g hΦ]
  refine add_le_add le_rfl ?_
  exact event_split g hq (measurable_crowd hP n) (crowd_le P n) hX hc hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
