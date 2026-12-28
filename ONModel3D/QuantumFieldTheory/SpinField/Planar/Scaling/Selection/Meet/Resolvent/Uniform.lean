module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Series
import Mathlib.Tactic.Positivity

/-! A single source solver for the whole finite window. Its growth
exponent can be fixed after the width of the window is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

open Asymptotics
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {γ ρ K D : ℝ} {M : Mode L R P ρ K}
    {l : Filter ι} {a δ : ι → ℝ} {n : ι → ℕ}
    {U V : ι → ℤ → H →L[ℝ] G}
    {W : ι → X × Sequence G →L[ℝ] Sequence H}

/-- The ordinary right inverse for the pin and for all source rows in
the finite window, with the extra layer retained. -/
def Solves (P : H →L[ℝ] X) (n : ℕ) (U V : ℤ → H →L[ℝ] G)
    (W : X × Sequence G →L[ℝ] Sequence H) : Prop :=
  ∀ f, P (W f 0) = f.1 ∧ ∀ i : ℤ, i.natAbs ≤ n → observation U V i (W f) = f.2 i

/-- The same inverse works at every sufficiently small exponential
discount. Its order of growth on a fixed multiple of the logarithmic
window is therefore arbitrarily small. -/
def Uniform (l : Filter ι) (a : ι → ℝ) (P : H →L[ℝ] X) (n : ι → ℕ)
    (U V : ι → ℤ → H →L[ℝ] G) (W : ι → X × Sequence G →L[ℝ] Sequence H) : Prop :=
  Slow l a W ∧ ∀ᶠ s in l, Solves P (n s) (U s) (V s) (W s)

private theorem small (hd : Tendsto δ l (𝓝 0)) (γ ρ K Q : ℝ) :
    ∀ᶠ s in l, δ s * cost γ ρ K Q * exp γ ≤ 1/2 := by
  have he := (hd.mul_const (cost γ ρ K Q)).mul_const (exp γ)
  rw [zero_mul,zero_mul] at he
  exact he.eventually_le_const (by norm_num)

theorem Right.uniform [CompleteSpace X] [CompleteSpace G]
    (h : Right M) (hρ : 0 < ρ) (hK : 0 ≤ K) (ha : PositiveScale l a)
    (hD : 0 ≤ D) (hn : ∀ᶠ s in l, (n s:ℝ) ≤ D * window a s)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s)) :
    ∃ W, Uniform l a P n U V W := by
  let good (s : ι) (T : X × Sequence G →L[ℝ] Sequence H) :=
    Solves P (n s) (U s) (V s) T ∧
    ∀ γ > (0:ℝ), γ < ρ → δ s * cost γ ρ K ‖P‖ * exp γ ≤ 1/2 →
      ‖T‖ ≤ 2 * cost γ ρ K ‖P‖ * exp (γ * (n s + 1:ℝ))
  have hx : ∀ᶠ s in l, ∃ T, good s T := by
    filter_upwards [small hd (ρ/2) ρ K ‖P‖, he] with s hs hc
    obtain ⟨C,hC,hv⟩ := h.correct (half_pos hρ) (half_lt_self hρ) hK hc.1 hc.2 hs
    exact ⟨output M (n s) C, fun f => ⟨output_center hC f,fun _ hi => output_step hC f hi⟩,
      fun η hη hr ht => output_bound (hv η hη hr ht) hη hr hK M⟩
  let T := fun s => Classical.epsilon (good s)
  have ht : ∀ᶠ s in l, good s (T s) := hx.mono fun _ hs => Classical.epsilon_spec hs
  refine ⟨T, ?_, ht.mono fun _ hs => hs.1⟩
  intro ε hε
  let r := min (ρ/2) (ε/(D+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hb : r * (D+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply IsBigO.of_bound (2 * cost r ρ K ‖P‖)
  filter_upwards [ht,small hd r ρ K ‖P‖,hn,ha.large] with s hs hu hv hw
  have hh : (n s:ℝ)+1 ≤ (D+1)*window a s := by
    rw [add_mul,one_mul]
    exact add_le_add hv hw
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le]
  refine (hs.2 r hr hr' hu).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (cost_nonneg hr hr' hK (norm_nonneg _))))
  rw [rate, Real.exp_le_exp, neg_neg]
  exact (mul_le_mul_of_nonneg_left hh hr.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (zero_le_one.trans hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
