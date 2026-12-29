module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
import Mathlib.Tactic.Linarith

/-! The radial cost combines the measured displacement and a positive time allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured

open Asymptotics Filter
open scoped Topology

/-- The measured displacement with a positive time allowance of order k. -/
abbrev cost {X : Type*} [NormedAddCommGroup X] (d : ℕ → X) (u : ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  Meet.scale d u k

variable {X : Type*} [NormedAddCommGroup X] {l : Filter ℕ} {u : ℕ → ℝ} {d : ℕ → X} {k : ℕ}

theorem positive (hu : ∀ n, 0 < u n) (d : ℕ → X) (k : ℕ) : ∀ n, 0 < cost d u k n :=
  fun n => add_pos_of_nonneg_of_pos (norm_nonneg _) (pow_pos (hu n) _)

theorem upper (ht : Tendsto u l (𝓝 0)) (hk : 0 < k) (hd : d =O[l] u) :
    cost d u k =O[l] u :=
  Path.Move.scale_bound ht hd hk

theorem displacement (hu : ∀ n, 0 < u n) (d : ℕ → X) (k : ℕ) :
    d =O[l] cost d u k :=
  IsBigO.of_norm_le fun n => le_add_of_nonneg_right (pow_nonneg (hu n).le k)

private theorem allowance (hu : ∀ n, 0 < u n) (d : ℕ → X) (k : ℕ) :
    (fun n => u n ^ k) =O[l] cost d u k := by
  refine IsBigO.of_norm_le fun n => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (hu n).le k)]
  exact le_add_of_nonneg_left (norm_nonneg (d n))

/-- The power floor controls the logarithmic window of the measured cost. -/
theorem window_bound (hu : ∀ n, 0 < u n) (ht : Tendsto u l (𝓝 0)) (hk : 0 < k)
    (hd : d =O[l] u) : Meet.window (cost d u k) =O[l] Meet.window u :=
  Meet.Weight.window_le ⟨hd.trans_tendsto ht, ht, .of_forall fun n => (hu n).le⟩ (.of_forall hu) hk

/-- At steps above twice the allowance, the displacement accounts for
at least half the measured cost. -/
theorem detect (l : Filter ℕ) (d : ℕ → X) (u : ℕ → ℝ) (k : ℕ) :
    ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * u n ^ k ≤ cost d u k n → c * cost d u k n ≤ ‖d n‖ := by
  refine ⟨1 / 2, half_pos one_pos, .of_forall fun n hn => ?_⟩
  change 2 * u n ^ k ≤ ‖d n‖ + u n ^ k at hn
  change (1 / 2) * (‖d n‖ + u n ^ k) ≤ ‖d n‖
  linarith only [hn]

variable [NormedSpace ℝ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Path.Series.Family ℕ X E}

/-- Adjacent Taylor agreement controls the change in the actual
constant term by the measured displacement and the chosen error floor. -/
theorem origin_jump (hu : ∀ n, 0 < u n) (ht : Tendsto u l (𝓝 0)) (hd : d =O[l] u)
    (hp : Meet.BoundedCoeff l p) (ha : Path.Move.Adjacent l u d p) (k : ℕ) :
    (fun n => Path.origin (p (n + 1)) - Path.origin (p n)) =O[l] cost d u k := by
  obtain ⟨m, hm⟩ := (ha k).exists
  have herror : (fun n => Meet.jet p m d n - Path.origin (p (n + 1))) =O[l] cost d u k :=
    hm.trans (allowance hu d k)
  have hjet : (fun n => Meet.jet p m d n - Path.origin (p n)) =O[l] fun n => ‖d n‖ := by
    refine (Path.centered_jet hp (hd.trans_tendsto ht) m).congr_left fun n => ?_
    change (Path.centered (p n)).partialSum (m + 1) (d n) =
      (p n).partialSum (m + 1) (d n) - Path.origin (p n)
    rw [Path.partialSum_split (p n) m (d n), add_sub_cancel_left]
  exact ((hjet.trans (displacement hu d k).norm_left).sub herror).congr_left
    fun n => sub_sub_sub_cancel_left _ _ _

/-- With a displacement jet, the next measured cost is bounded by the
current one. -/
theorem next (hu : ∀ n, 0 < u n) (ht : Tendsto u l (𝓝 0))
    (hnext : (fun n => u (n + 1)) =O[l] u) (hd : d =O[l] u)
    (hp : ∃ p : Path.Series.Family ℕ X X, Meet.BoundedCoeff l p ∧
      (∀ n, Path.origin (p n) = d n) ∧ Path.Move.Adjacent l u d p) (k : ℕ) :
    (fun n => cost d u k (n + 1)) =O[l] cost d u k := by
  obtain ⟨p, hp, ho, ha⟩ := hp
  have hjump : (fun n => d (n + 1) - d n) =O[l] cost d u k := by
    simpa only [ho] using origin_jump hu ht hd hp ha k
  have hdis : (fun n => d (n + 1)) =O[l] cost d u k :=
    (hjump.add (displacement hu d k)).congr_left fun n => sub_add_cancel _ _
  exact hdis.norm_left.add ((hnext.pow k).trans (allowance hu d k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured
end
