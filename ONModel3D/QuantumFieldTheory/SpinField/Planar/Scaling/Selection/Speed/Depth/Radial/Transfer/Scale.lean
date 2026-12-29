module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured

/-! A scale between the original cost and a fixed power of that cost
preserves agreement to every order. Evaluations at the smaller scale
use its upper bound to enter the original evaluation estimates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer

open Asymptotics Filter Selection.Path
open Path.Series (Family)
open scoped Topology

variable {ι X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {u w : ι → ℝ} {k : ℕ}

theorem power (hk : (fun i => u i ^ k) =O[l] w) (N : ℕ) :
    (fun i => u i ^ (k * N)) =O[l] fun i => w i ^ N := by
  simpa only [pow_mul] using hk.pow N

omit [NormedSpace ℝ X] in
private theorem power_direction (hk : (fun i => u i ^ k) =O[l] w) (N m : ℕ) :
    (fun z : ι × X => u z.1 ^ (k * N) * ‖z.2‖ ^ m) =O[l ×ˢ ⊤]
      fun z => w z.1 ^ N * ‖z.2‖ ^ m :=
  ((power hk N).comp_tendsto tendsto_fst).mul (isBigO_refl _ _)

omit [NormedSpace ℝ E] in
theorem agree {f g : ℕ → ι → E} (h : Move.Agree l u f g)
    (hk : (fun i => u i ^ k) =O[l] w) : Move.Agree l w f g := by
  intro N
  exact (h (k * N)).mono fun _ hm => hm.trans (power hk N)

theorem adjacent {b : Filter ℕ} {u w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X E}
    (h : Move.Adjacent b u d p) (hk : (fun n => u n ^ k) =O[b] w) :
    Move.Adjacent b w d p :=
  agree h hk

theorem evaluates {p : Family ι X E} {W : E → F} {A : Family ι X F}
    (h : Move.Evaluates l u p W A) (hw : w =O[l] u) (hk : (fun i => u i ^ k) =O[l] w) :
    Move.Evaluates l w p W A := by
  refine ⟨h.bounded, fun y hy => ?_⟩
  have hfst : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  exact agree (h.value y (hy.trans (hw.comp_tendsto hfst))) (hk.comp_tendsto hfst)

theorem represents {A : Family ι X E} {p : ℕ → Family ι X E}
    (h : Secant.Represents l u A p) (hk : (fun i => u i ^ k) =O[l] w) :
    Secant.Represents l w A p := by
  intro m N
  exact (h m (k * N)).mono fun _ hm => hm.trans (power_direction hk N m)

theorem translates {d : ι → X} {p q : Family ι X E}
    (h : Move.Translates l u d p q) (hk : (fun i => u i ^ k) =O[l] w) :
    Move.Translates l w d p q :=
  represents h hk

theorem close {p q : Family ι X E} (h : Series.Close l u p q)
    (hk : (fun i => u i ^ k) =O[l] w) : Series.Close l w p q :=
  fun m N => (h m (k * N)).trans (power_direction hk N m)

theorem modulo {f : Family ι X G} {p q : Family ι X E} (h : Series.Modulo l u f p q)
    (hk : (fun i => u i ^ k) =O[l] w) : Series.Modulo l w f p q := by
  obtain ⟨A, hA, hr⟩ := h
  exact ⟨A, hA, close hr hk⟩

omit [NormedSpace ℝ X] in
theorem allowance {b : Filter ℕ} {u : ℕ → ℝ} {d : ℕ → X}
    (hu : ∀ n, 0 < u n) :
    (fun n => u n ^ k) =O[b] Measured.cost d u k := by
  refine IsBigO.of_norm_le fun n => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (hu n).le k)]
  exact le_add_of_nonneg_left (norm_nonneg (d n))

omit [NormedSpace ℝ X] in
theorem positiveScale {b : Filter ℕ} {u : ℕ → ℝ} {d : ℕ → X}
    (hu : ∀ n, 0 < u n) (ht : Tendsto u b (𝓝 0)) (hk : 0 < k) (hd : d =O[b] u) :
    Meet.PositiveScale b (Measured.cost d u k) :=
  ⟨Eventually.of_forall (Measured.positive hu d k), (Measured.upper ht hk hd).trans_tendsto ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer
end
