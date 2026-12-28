module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted inverse independent of the outer length, with the
same correction operator at all small discounts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {γ ρ K : ℝ} {M : Mode L R P ρ K}

/-- Only sources inside the same window are used in this estimate. -/
def Estimate (n : ℕ) (W : X × Sequence G →L[ℝ] Sequence H) (γ A : ℝ) : Prop :=
  ∀ (f : X × Sequence G) (B : ℝ), 0 ≤ B → ‖f.1‖ ≤ B →
    (∀ j : ℤ, j.natAbs ≤ n → ‖f.2 j‖ ≤ B * discount γ j) →
    ∀ i, ‖W f i‖ ≤ A * B * discount γ i

theorem discounted {n : ℕ} {f : X × Sequence G} {B : ℝ}
    (hB : 0 ≤ B) (hp : ‖f.1‖ ≤ B)
    (hs : ∀ j : ℤ, j.natAbs ≤ n → ‖f.2 j‖ ≤ B * discount γ j) :
    ‖tilt X G (interval n) (-γ) (collect X G (interval n) f)‖ ≤ B := by
  rw [Prod.norm_def]
  refine max_le hp ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_)
  change ‖discount (-γ) j.val • f.2 j.val‖ ≤ _
  rw [norm_smul_of_nonneg (discount_pos _ _).le]
  refine (mul_le_mul_of_nonneg_left (hs j.val (member.mp j.property))
    (discount_pos _ _).le).trans_eq ?_
  rw [mul_left_comm, discount, discount, ← Real.exp_add, ← add_mul, neg_add_cancel,
    zero_mul, Real.exp_zero, mul_one]

theorem estimate {n : ℕ} {C : Data X G (interval n) →L[ℝ] Data X G (interval n)}
    (h : ∀ f, ‖tilt X G (interval n) (-γ) (C f)‖ ≤
      2 * ‖tilt X G (interval n) (-γ) f‖)
    (hγ : 0 < γ) (hρ : γ < ρ) (hK : 0 ≤ K) (M : Mode L R P ρ K) :
    Estimate n (output M n C) γ (2 * cost γ ρ K ‖P‖) := by
  intro f B hB hp hs i
  have hc := cost_nonneg hγ hρ hK (norm_nonneg P)
  by_cases hi : i.natAbs ≤ n+1
  · let u := collect X G (interval n) f
    have he := (h u).trans (mul_le_mul_of_nonneg_left (discounted hB hp hs)
      (by norm_num : (0:ℝ) ≤ 2))
    have hb := Resolvent.bound hγ hρ hK M (tilt X G (interval n) (-γ) (C u)) i
    rw [tilt_reverse] at hb
    rw [output_apply f hi]
    refine hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc)
      (discount_pos _ _).le).trans_eq ?_)
    ring
  rw [output,store_apply,ite_eq_right hi,norm_zero]
  exact mul_nonneg (by positivity) (discount_pos _ _).le

/-- A single solver, independent of the growth exponent. -/
structure Solution (l : Filter ι) (P : H →L[ℝ] X) (n : ι → ℕ)
    (U V : ι → ℤ → H →L[ℝ] G) (W : ι → X × Sequence G →L[ℝ] Sequence H) (ρ : ℝ) : Prop where
  solves : ∀ᶠ s in l, Solves P (n s) (U s) (V s) (W s)
  positive : 0 < ρ
  estimate : ∀ γ > (0:ℝ), γ < ρ → ∃ C ≥ (0:ℝ), ∀ᶠ s in l, Estimate (n s) (W s) γ C

/-- Construct the same inverse even when the window grows faster
than any multiple of the logarithmic scale. -/
theorem inverse [CompleteSpace X] [CompleteSpace G] {l : Filter ι}
    {n : ι → ℕ} {U V : ι → ℤ → H →L[ℝ] G} {δ : ι → ℝ}
    (h : Right M) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s)) :
    ∃ W, Solution l P n U V W ρ := by
  have small (γ : ℝ) :
      ∀ᶠ s in l, δ s * cost γ ρ K ‖P‖ * exp γ ≤ 1/2 := by
    have ht := (hd.mul_const (cost γ ρ K ‖P‖)).mul_const (exp γ)
    rw [zero_mul,zero_mul] at ht
    exact ht.eventually_le_const (by norm_num)
  let good (s : ι) (T : X × Sequence G →L[ℝ] Sequence H) :=
    Solves P (n s) (U s) (V s) T ∧
    ∀ γ > (0:ℝ), γ < ρ → δ s * cost γ ρ K ‖P‖ * exp γ ≤ 1/2 →
      Estimate (n s) T γ (2 * cost γ ρ K ‖P‖)
  have hx : ∀ᶠ s in l, ∃ T, good s T := by
    filter_upwards [small (ρ/2), he] with s hs hc
    obtain ⟨C,hC,hv⟩ := h.correct (half_pos hρ) (half_lt_self hρ) hK hc.1 hc.2 hs
    exact ⟨output M (n s) C, fun f => ⟨output_center hC f,fun _ hi => output_step hC f hi⟩,
      fun η hη hr ht => estimate (hv η hη hr ht) hη hr hK M⟩
  let T := fun s => Classical.epsilon (good s)
  have ht : ∀ᶠ s in l, good s (T s) := hx.mono fun _ hs => Classical.epsilon_spec hs
  refine ⟨T,ht.mono (fun _ hs => hs.1),hρ,?_⟩
  intro γ hγ hr
  refine ⟨_,mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (cost_nonneg hγ hr hK (norm_nonneg P)),?_⟩
  filter_upwards [ht,small γ] with s hs hu
  exact hs.2 γ hγ hr hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
