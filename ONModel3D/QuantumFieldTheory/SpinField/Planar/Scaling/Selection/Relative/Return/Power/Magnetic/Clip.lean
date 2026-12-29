module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary moment order for the clipping remainder in the
actual magnetic plan and its height average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian
open Equator.Window.Ramp
open Budget.Plan (Grid)
open Budget.Plan.Scale (step sigma omega windowMass precision)
open Budget.Plan.Pulse (error allowance allowance_nonneg weighted_sum price price_nonneg accumulate payment)
open Budget.Trial
open Budget.Trial.Magnetic
open Budget.Geometry (location)
open scoped ENNReal

variable {ν μ : Channel.State} {R : ℕ} {N : ℝ} {U V J P : Finset Site}

def clipOrder (σ : ℝ) (p : ℕ) : ℕ := ⌈2 * (p : ℝ) / σ⌉₊

theorem clipOrder_le {σ : ℝ} (hσ : 0 < σ) (p : ℕ) :
    2 * (p : ℝ) ≤ σ * (clipOrder σ p + 1 : ℝ) := by
  rw [← div_le_iff₀' hσ]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

private theorem omega_pow {α h : ℝ} (hn : 1 ≤ N) (p k : ℕ)
    (hk : 2 * (p : ℝ) ≤ sigma α h * (k + 1 : ℝ)) :
    (omega α h N ^ 2) ^ (k+1) ≤ 1 / N ^ p := by
  have hp := zero_le_one.trans hn
  rw [omega, ← Real.rpow_mul_natCast hp, ← Real.rpow_mul_natCast hp,
    one_div, ← Real.rpow_natCast, ← Real.rpow_neg hp]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast
  linarith only [hk]

theorem error_tag (t : Grid ν R N) (W : Finset Site) (ω : t.Ω W) (b : ↥(t.B W))
    {i : ℕ} (hi : i < t.f) (p k : ℕ) (hk : 2 * (p : ℝ) ≤ t.σ * (k + 1 : ℝ)) :
    24 * error ν (t.tag W ω b i) k ≤ allowance t.C k / N^p := by
  let o := location t.r ω b
  let q := omega t.α (step t.J) N
  have ha := t.resolution.growth
  have hl : 1 ≤ t.length i := t.resolution.inner.trans (t.radii hi).1
  have hs := Relay.trial_square (o := o) ha hl (Relay.PairBound.full ha.free _) q
  have hc := ha.constant_pos
  have hm := Budget.Plan.Pulse.even ha.free _ _ (by positivity : 0 ≤ 4096 * t.C * q^2) hs (k+1)
  have hw : (q^2)^(k+1) ≤ 1/N^p := omega_pow t.resolution.large.le p k hk
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [mul_pow (4096 * t.C), Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (allowance_nonneg hc.le k)).trans_eq (by ring : allowance t.C k * (1/N^p) = _))
  unfold allowance
  exact le_of_eq (by ring)

theorem single (t : Grid ν R N) (p : ℕ) (W : Finset Site) (ω : t.Ω W) (b : ↥(t.B W))
    {i : ℕ} (hi : i < t.f) (hμ : ResamplesWindow betaChi U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) {D : Finset White.Tag} (hd : ∀ d ∈ D, d.1 ∈ U)
    {A : Finset Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hv : V ⊆ U)
    (hs : (t.tag W ω b i).2.1 ⊆ V) (hn : t.tag W ω b i ∉ A)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k) :
    UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D))
        (fresh (insert (t.tag W ω b i) A)) ≤
      UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D)) (fresh A) +
        allowance t.C (clipOrder t.σ p) / N^p + (t.tag W ω b i).2.2^2 *
          ∑ x ∈ V, price μ X U J P D A x * windowMass (location t.r ω b) (t.length i) x := by
  rw [show insert (t.tag W ω b i) A = A ∪ {t.tag W ω b i} by simp, fresh_union,
    UniqueCFT.Entropy.cmi_chain, add_assoc]
  apply add_le_add_right
  refine (Budget.Plan.Pulse.cmi hμ X hp hj hd ha (hs.trans hv) hn (clipOrder t.σ p)).trans
    (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (hm _ hs _) (by norm_num)).trans
      (error_tag t W ω b hi p _ (clipOrder_le t.resolution.reserve p))
  exact (weighted_sum (fun x => ∑ i : Fin 2, ∫ z,
    ((∫ σ, Channel.signal x σ i ∂(state μ X U (J ∪ P) D A z).toMeasure) -
      ∫ σ, Channel.signal x σ i ∂(state μ X U J D A z).toMeasure)^2 ∂Magnetic.law μ X A)
    (t.tag W ω b i).2.2 (o := location t.r ω b) (l := t.length i) hs).le

local notation "I" => Set.Icc (0:ℝ) 1

def height (t : Grid ν R N) (p : ℕ) (W : Finset Site)
    (hμ : ResamplesWindow betaChi U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (D : ℝ → Finset White.Tag)
    (hd : ∀ s ∈ I, ∀ d ∈ D s, d.1 ∈ U) (hv : V ⊆ U)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k)
    {K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ ω : t.Ω W, ∀ b : ↥(t.B W), ∀ i : ℕ, i < t.f → (t.tag W ω b i).2.1 ⊆ V)
    (hf : ∀ L, Grid.Inside V L → IntegrableOn
      (fun s => UniqueCFT.Entropy.cmi (H μ X) (old (truth P))
        (old (White.labels J (D s))) (fresh L)) I)
    (he : ∀ L, Grid.Inside V L → ∀ x ∈ V,
      IntegrableOn (fun s => price μ X U J P (D s) L x) I)
    (hb : ∀ L, Grid.Inside V L → (∑ x ∈ V, ∫ s in I, price μ X U J P (D s) L x) ≤
      K * (boxSum ν R / precision t.α ν R t.r)) :
    t.MagneticPrice W V (payment μ X J P D) (allowance t.C (clipOrder t.σ p) / N^p) K where
  H L x := ∫ s in I, price μ X U J P (D s) L x
  error := div_nonneg (allowance_nonneg t.resolution.growth.constant_pos.le _)
    (pow_nonneg t.size.base.le _)
  constant := hk
  cover := hc
  nonneg _ _ _ _ := integral_nonneg fun _ => price_nonneg ..
  budget := hb
  single L hL ω b i hi hn := by
    have hs := hc ω b i hi
    have ht : Grid.Inside V (insert (t.tag W ω b i) L) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hs
      exact hL _ h
    exact accumulate (hf _ ht) (hf _ hL) (he _ hL) fun s hy =>
      single t p W ω b hi hμ X hp hj (hd s hy) (fun _ h => (hL _ h).trans hv) hv hs hn hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic
end
