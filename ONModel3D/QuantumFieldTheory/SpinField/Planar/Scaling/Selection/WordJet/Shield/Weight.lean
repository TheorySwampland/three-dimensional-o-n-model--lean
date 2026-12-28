module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Layout
import Mathlib.Tactic.Positivity

/-! The exponential of a sum of local potentials supplies all projected
weights and the common fourth moment for every deletion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine
open scoped Classical

variable {Ω B U V A I : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V} {σ : Ω → Ω → Ω}
    {S : Finset I} {T : Finset A} {P : A → Ω → Direction} {tag : A → Option I}
    {k : ℕ} {K H δ : ℝ}

theorem Switch.tilt {f : Ω → Direction} (h : Switch s b σ)
    (hf : ∀ x ∈ s, constantCoeff (f x) = 0)
    (he : ∀ x ∈ s, ∀ y ∈ s, b x = b y → f (σ x y) + f (σ y x) = f x + f y) :
    Preserved s b σ (fun x => tilt (f x)) := by
  intro x hx y hy hb
  rw [← tilt_add (hf _ (h.mem x hx y hy)) (hf _ (h.mem y hy x hx)), he x hx y hy hb,
    tilt_add (hf x hx) (hf y hy)]

theorem project_congr {f g : Ω → Direction} (h : ∀ x ∈ s, f x = g x) (q : Ω → ℝ)
    (b : Ω → B) (x : Ω) : project s q b f x = project s q b g x := by
  rw [project_eq, project_eq]
  exact sum_congr rfl fun y hy => by rw [h y hy]

theorem defect_congr {f g : Ω → Direction} (h : ∀ x ∈ s, f x = g x)
    (q : Ω → ℝ) (b : Ω → B) (u : Ω → U) (v : Ω → V) :
    defect b u v s q f = defect b u v s q g := by
  funext x
  simp only [defect, project_congr h]

def cost (n k : ℕ) (K : ℝ) : ℝ :=
  ((n+1:ℝ)^(k*4+1) * ((k+1:ℝ)^(k*4) * K)) * Real.exp 1 ^ 4

theorem cost_one (n k : ℕ) (hK : 1 ≤ K) : 1 ≤ cost n k K :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) hK))
    (one_le_pow₀ (Real.one_le_exp_iff.mpr zero_le_one))

/-- The per-term tests are on the individual potentials. The remote
potential is simply one more index, with no finite range restriction. -/
structure Potentials (s : Finset Ω) (q : Ω → ℝ) (T : Finset A) (P : A → Ω → Direction)
    (k : ℕ) (K : ℝ) : Prop where
  nonneg : ∀ x ∈ s, 0 ≤ q x
  mass : ∑ x ∈ s, q x ≤ 1
  one : 1 ≤ K
  zero : ∀ i ∈ T, ∀ x ∈ s, constantCoeff (P i x) = 0
  moment : ∀ i ∈ T, ∑ x ∈ s, q x * (1 + testNorm k 1 (P i x))^(k*(k*4)) ≤ K

def density (T : Finset A) (P : A → Ω → Direction) (x : Ω) :=
  tilt (∑ i ∈ T, P i x)

theorem Potentials.factor (h : Potentials s q T P k K) {x : Ω} (hx : x ∈ s) :
    density T P x = ∏ i ∈ T, tilt (P i x) :=
  tilt_sum (fun i hi => h.zero i hi x hx)

theorem Potentials.mass_bound (h : Potentials s q T P k K) :
    ∑ x ∈ s, q x ≤ (k+1:ℝ)^(k*4) * K :=
  h.mass.trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) h.one)

theorem Potentials.fourth (h : Potentials s q T P k K) :
    ∑ x ∈ s, q x * testNorm k 1 (density T P x)^4 ≤ cost T.card k K := by
  refine le_trans ?_ (product_moment (k := k) (p := 4) (T := T) (F := fun i x => tilt (P i x))
    h.nonneg h.mass_bound (fun i hi x hx => tilt_unit (h.zero i hi x hx))
    (fun i hi => tilt_moment h.nonneg (h.zero i hi) (h.moment i hi)))
  exact sum_le_sum fun x hx => by rw [h.factor hx]

theorem Potentials.separation (h : Potentials s q T P k K)
    (hl : Layout s q b u v S T tag (fun i x => tilt (P i x)) δ)
    (hk : k < S.card) (hH : 0 < H) (hd : 0 ≤ δ) :
    ∑ x ∈ s, q x * |coeff k (defect b u v s q (density T P) x)| ≤
      (2:ℝ)^S.card * (H * (4*δ) + 8 * cost T.card k K / H) := by
  rw [defect_congr (fun x hx => h.factor hx)]
  exact hl.bound h.nonneg hk hH hd h.mass_bound (fun i hi x hx => tilt_unit (h.zero i hi x hx))
    (fun i hi => tilt_moment h.nonneg (h.zero i hi) (h.moment i hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
