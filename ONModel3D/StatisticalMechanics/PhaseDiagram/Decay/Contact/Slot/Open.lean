module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Grow
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear

/-! The open paths from the window to itself with an arbitrary source, and the sum over
the paths of slots as an integral of these open paths over the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open Affinity (paths paths_mono)
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {f : V → ℝ} {g : (V → ℝ) → ℝ}
  {l : ℝ}

/-- The open paths with both ends in the window `f` and the source `g`. -/
def opens (J : V → V → ℝ) (f : V → ℝ) (g : (V → ℝ) → ℝ) (r : V → ℝ) : ℝ :=
  ∑ y, f y * path J (fun z r => f z * g r) y r

theorem opens_tame (hJ0 : ∀ x y, 0 ≤ J x y) (hl : 0 < l) (hr : ∀ i, 4 * rate J i ≤ l)
    (hg : Tame (fun _ => l) g) : Tame (fun _ => l) (opens J f g) :=
  Tame.sum (fun _ => hl.le) _ fun y _ =>
    (path_tame hJ0 hl hr (fun z => hg.const_mul (f z)) y).const_mul (f y)

theorem opens_nonneg (hJ0 : ∀ x y, 0 ≤ J x y) (hf : ∀ x, 0 ≤ f x) (hg : ∀ r, 0 ≤ g r)
    (r : V → ℝ) : 0 ≤ opens J f g r :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y)
    (path_nonneg hJ0 (fun z r => mul_nonneg (hf z) (hg r)) y r)

theorem opens_abs (hg : ∀ r : V → ℝ, g (fun x => |r x|) = g r) (r : V → ℝ) :
    opens J f g (fun x => |r x|) = opens J f g r :=
  Finset.sum_congr rfl fun y _ => by rw [path_abs (fun z r => by rw [hg r]) y r]

/-- The paths of slots under the integral over the amplitudes. -/
theorem paths_moment {τ : Type} [DecidableEq τ] {d : V → ℝ} {G : V → V → ℝ} (hJ0 : ∀ x y, 0 ≤ J x y)
    (hl : 0 < l) (hr : ∀ i, 4 * rate J i ≤ l) (hd : ∀ y, l < d y)
    (hG : ∀ u w : V → ℝ, (∀ x, d x * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    (hGs : ∀ x y, G x y = G y x) (hg : Tame (fun _ => l) g) (π : τ → V) {S : Finset τ} {o : τ}
    (ho : o ∉ S) :
    2 * paths (fun a a' => 2 * G (π a) (π a')) (fun a => ∑ y, G (π a) y * f y)
        (fun T => moment d π T g) S + gram G f f * moment d π S g = moment d π S (opens J f g) := by
  let c (s : τ) : V → ℝ := if s = o then f else Pi.single (π s) 1
  have hco : c o = f := ite_eq_left rfl
  have hcs {s : τ} (hs : s ∈ S) : c s = Pi.single (π s) 1 :=
    ite_eq_right fun h : s = o => ho (by rwa [h] at hs)
  have hφ := fun y => path_tame hJ0 hl hr (fun z => hg.const_mul (f z)) y
  have h1 := trail_moment_of_tame (c := c) (x := π) (j := o) hG (fun _ => hl.le) hd hco hg hφ
    (fun i => path_eq (fun z => (hg.const_mul (f z)).1) i) S (fun s hs => hcs hs) o
  rw [trail_paths (β := fun a => ∑ y, G (π a) y * f y) (c := fun a a' => 2 * G (π a) (π a')),
    hco] at h1
  · have h2 : moment d π S (opens J f g) = ∑ y, f y * moment d π S
        (path J (fun z r => f z * g r) y) := by
      rw [show opens J f g = fun r => ∑ y, f y * path J (fun z r => f z * g r) y r from rfl,
        moment_sum (fun _ => hl.le) _ (fun y _ => (hφ y).const_mul (f y)) hd]
      exact Finset.sum_congr rfl fun y _ => moment_const_mul _ _ _
    rw [h2]
    linarith
  · intro k hk
    rw [hco, hcs hk]
    simp only [gram, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => by rw [hGs, mul_comm])
  · intro k hk
    rw [hco, hcs hk]
    simp only [gram, Pi.single_apply, ite_mul, one_mul, zero_mul]
    refine congrArg _ ?_
    rw [Finset.sum_eq_single (π k) (fun y _ hy => by simp [hy]) (by simp)]
    simp
  · intro k hk m hm
    rw [hcs hk, hcs hm]
    refine congrArg _ ?_
    simp only [gram, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (π k) (fun y _ hy => by simp [hy]) (by simp)]
    simp

omit [DecidableEq V] in
/-- The direct contraction of the window vanishes with the size of the amplitudes. -/
theorem gram_le {d : ℝ} {G : V → V → ℝ} (hr : ∀ i, rate J i ≤ l) (hd : l < d)
    (hG : ∀ u w : V → ℝ, (∀ x, d * u x - ∑ y, J x y * u y = w x) → ∀ x, u x = ∑ y, G x y * w y)
    (hG0 : ∀ x y, 0 ≤ G x y) (hf : ∀ x, 0 ≤ f x) : gram G f f ≤ (∑ x, f x) ^ 2 / (d - l) := by
  have hdl : 0 < d - l := sub_pos.mpr hd
  have h1 (x y : V) : G x y ≤ 1 / (d - l) := by
    have h2 := hG (fun _ => 1) (fun x => d - rate J x) (fun x => by simp [rate]) x
    rw [le_div_iff₀ hdl]
    calc G x y * (d - l) ≤ G x y * (d - rate J y) :=
          mul_le_mul_of_nonneg_left (by linarith [hr y]) (hG0 x y)
      _ ≤ ∑ y, G x y * (d - rate J y) := Finset.single_le_sum
          (f := fun y => G x y * (d - rate J y))
          (fun z _ => mul_nonneg (hG0 x z) (by linarith [hr z])) (Finset.mem_univ y)
      _ = 1 := h2.symm
  calc _ ≤ ∑ y, ∑ z, f y * (1 / (d - l)) * f z :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 y z) (hf y)) (hf z)
    _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

theorem paths_mono_of {τ : Type} [DecidableEq τ] {C : τ → τ → ℝ} {β : τ → ℝ}
    {φ ψ : Finset τ → ℝ} {S : Finset τ} (hC : ∀ j k, 0 ≤ C j k) (hβ : ∀ k, 0 ≤ β k)
    (h : ∀ T ⊆ S, φ T ≤ ψ T) : paths C β φ S ≤ paths C β ψ S := by
  classical
  rw [paths_congr (φ := φ) (ψ := fun T => if T ⊆ S then φ T else ψ T) fun T hT =>
    (ite_eq_left hT).symm]
  refine paths_mono hC hβ (fun T => ?_) S
  split_ifs with hT
  exacts [h T hT, le_rfl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
