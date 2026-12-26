module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Visit
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Average

/-! Mean entropy per site and the average of a table of predictions.
Only the coin probabilities, not the thresholds, enter the averaging identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Scan
open Moderate.Variance (Tame)
open LayerBridge.Capacity (mean_const_mul mean_const)

abbrev Total (T : Type) (R : ℕ) (N : ℕ+) := Tape T R → Config T N → ℝ

variable {N : ℕ+} {T κ : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {H : Config T N → ℝ} {P : Plan T R}

def Coins (P : Plan T R) : Prop := (∀ r, 0 < P.p r) ∧ ∀ r, P.p r ≤ 1

def scaled (H : Config T N → ℝ) (P : Plan T R) (f : Total T R N) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ ω, pathMass P.p ω * mean H (f ω)

omit [DecidableEq T] in
theorem Coins.path (hp : Coins P) (ω : Tape T R) : 0 ≤ pathMass P.p ω :=
  pathMass_nonneg (fun r => (hp.1 r).le) hp.2 ω

theorem Coins.avg_compare (hp : Coins P) {f g : Table T R N}
    (h : ∀ x ω, mean H (f x ω) ≤ mean H (g x ω)) : avg H P f ≤ avg H P g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (h x ω) (hp.path ω)) (by positivity)

theorem Coins.avg_mono (hp : Coins P) (hH : Continuous H) {f g : Table T R N}
    (hf : ∀ x ω, Tame (f x ω)) (hg : ∀ x ω, Tame (g x ω))
    (h : ∀ x ω σ, f x ω σ ≤ g x ω σ) : avg H P f ≤ avg H P g :=
  hp.avg_compare fun x ω => Variance.mean_tame_mono hH (hf x ω) (hg x ω) (h x ω)

theorem Coins.avg_nonneg (hp : Coins P) (H : Config T N → ℝ) {f : Table T R N}
    (hf : ∀ x ω σ, 0 ≤ f x ω σ) : 0 ≤ avg H P f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hp.path ω) (Record.mean_nonneg (hf x ω)))

theorem Coins.avg_bound [Nonempty T] (hp : Coins P) (hH : Continuous H)
    {f : Table T R N} (hf : ∀ x ω, Tame (f x ω)) {c : ℝ} (h : ∀ x ω σ, f x ω σ ≤ c) :
    avg H P f ≤ c :=
  (hp.avg_mono hH hf (g := fun _ _ _ => c) (fun _ _ => Variance.tame_const c) h).trans_eq
    (Sweep.avg_const P hH c)

theorem Coins.scaled_mono (hp : Coins P) (hH : Continuous H) {f g : Total T R N}
    (hf : ∀ ω, Tame (f ω)) (hg : ∀ ω, Tame (g ω))
    (h : ∀ ω σ, f ω σ ≤ g ω σ) : scaled H P f ≤ scaled H P g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (Variance.mean_tame_mono hH (hf ω) (hg ω) (h ω)) (hp.path ω)) (by positivity)

theorem scaled_add (P : Plan T R) (hH : Continuous H) {f g : Total T R N}
    (hf : ∀ ω, Tame (f ω)) (hg : ∀ ω, Tame (g ω)) :
    scaled H P (fun ω σ => f ω σ + g ω σ) = scaled H P f + scaled H P g := by
  simp only [scaled, Variance.mean_tame_add hH (hf _) (hg _), mul_add, Finset.sum_add_distrib]

theorem scaled_mul (H : Config T N → ℝ) (P : Plan T R) (c : ℝ) (f : Total T R N) :
    scaled H P (fun ω σ => c * f ω σ) = c * scaled H P f := by
  simp only [scaled, mean_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem scaled_sum (P : Plan T R) (hH : Continuous H)
    (s : Finset κ) {f : κ → Total T R N} (hf : ∀ i ω, Tame (f i ω)) :
    scaled H P (fun ω σ => ∑ i ∈ s, f i ω σ) = ∑ i ∈ s, scaled H P (f i) := by
  have he (ω) := mean_sum hH s (fun i => hf i ω)
  simp only [scaled, he, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem scaled_sites (P : Plan T R) (hH : Continuous H) {f : Table T R N}
    (hf : ∀ x ω, Tame (f x ω)) :
    scaled H P (fun ω σ => ∑ x, f x ω σ) = avg H P f := by
  rw [scaled_sum P hH Finset.univ hf, avg, Finset.mul_sum]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
