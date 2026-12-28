module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

/-! Fixed-order residence estimates on actual graphs. The tolerance depends
on the scale and order, and is independent of the entrance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open MeasureTheory NonGaussian Bridge
open Relative (block duration duration_pos duration_grow)
open Relative.Weak (State)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem near (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      (g : Bridge.Graph I E) {q : I → ℝ} {D : Finset I} (loc : I → Site) (P : Site → I) {o},
      0 ≤ q → q ≤ 1 → (∀ x ∈ block o i, loc (P x) = x) →
      (∀ x ∈ block o i, q (P x) = 1) →
      Weak.Interior ν (State.ofGraph g q P) (block o i) δ → D = (block o i).image P → ∀ a,
      ∑ b ∈ D, Marked.total g q a b (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) ≤
        ENNReal.ofReal (C * duration ν ρ i ^ k * ∑ b ∈ D, response g q a b) := by
  obtain ⟨C,hC,hh⟩ := Weak.moments hν hρ hρ' k
  refine ⟨C,hC,fun i => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := hh i
  refine ⟨δ,hδ,?_⟩
  intro I E _ _ _ g q D loc P o hq hu hr hc hp he a
  have hi : Set.InjOn P (block o i) :=
    fun x hx y hy h => (hr _ hx).symm.trans ((congrArg loc h).trans (hr _ hy))
  obtain ⟨f,w,_,hf,hflow⟩ := Mark.flow g hq hu loc P (block o i) hr hc a
  let _ : ∀ t, IsFiniteMeasure (Relative.family g q a f t) := fun t =>
    Marked.law_finite _ _ _ hq
  rw [he,row_image g hq hu hf hi,← Mark.mass_image g hq a hf hi]
  exact ENNReal.ofReal_le_ofReal
    (hd hflow (Mark.interior_approx g hf hp) le_rfl (Finset.Subset.refl _))

theorem powers (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      (g : Bridge.Graph I E) {q : I → ℝ} {D T Y : Finset I} (loc : I → Site) (P : Site → I)
      {o}, 0 ≤ q → q ≤ 1 → (∀ x ∈ block o (j+i), loc (P x) = x) →
      (∀ x ∈ block o (j+i), q (P x) = 1) →
      Weak.Interior ν (State.ofGraph g q P) (block o (j+i)) δ →
      D = (block o (j+i)).image P → T ⊆ D → Y ⊆ D → ∀ a,
      ∑ b ∈ T, Marked.total g q a b
        (fun r => ENNReal.ofReal (Marked.unitTime Y (duration ν ρ i) r ^ k)) ≤
        ENNReal.ofReal (C * ∑ b ∈ D, response g q a b) := by
  obtain ⟨C,hC,he⟩ := near hν hρ hρ' k
  refine ⟨C * (((2:ℝ)^j)^3)^k,by positivity,fun i => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := he (j+i)
  refine ⟨δ,hδ,?_⟩
  intro I E _ _ _ g q D T Y loc P o hq hu hr hc hp hb ht hy a
  have hd := duration_pos hν ρ i
  refine (subset g hq hu hd a ht hy k).trans ((ENNReal.div_le_div_right
    (hh g loc P hq hu hr hc hp hb a) _).trans ?_)
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hd k)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hd k)]
  have hw := pow_le_pow_left₀ (duration_pos hν ρ (j+i)).le (duration_grow hν hρ i j) k
  rw [mul_pow] at hw
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC))
    (Finset.sum_nonneg (s := D) (fun b _ => response_nonneg g q a b))).trans_eq (by ring)

theorem window_moment (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      (g : Bridge.Graph I E) {q : I → ℝ} {D Y : Finset I} (loc : I → Site) (P : Site → I)
      {o}, 0 ≤ q → q ≤ 1 → (∀ x ∈ block o (j+i), loc (P x) = x) →
      (∀ x ∈ block o (j+i), q (P x) = 1) →
      Weak.Interior ν (State.ofGraph g q P) (block o (j+i)) δ →
      D = (block o (j+i)).image P → Y ⊆ D →
      Chain.timeMoment g q D Y (duration ν ρ i) k ≤ C * Chain.mag g q D := by
  obtain ⟨C,hC,he⟩ := powers hν hρ hρ' j k
  refine ⟨C,hC,fun i => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := he i
  refine ⟨δ,hδ,?_⟩
  intro I E _ _ _ g q D Y loc P o hq hu hr hc hp hb hy
  refine Chain.total_cost g hq (duration_pos hν ..) ?_ D k hC.le
    (hh g loc P hq hu hr hc hp hb (Finset.Subset.refl _) hy)
  intro y hy'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hb ▸ hy hy')
  exact hc x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
