module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charge additive errors to the density of the inner cell, even for a very distant endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A : Finset Site} {δ ε : ℝ}
open NonGaussian.Charge.Tail (radius)
open NonGaussian.Bridge.Chain.Adaptive (lattice lattice_pair lattice_visit)

variable {i k : ℕ} {o x t : Site} {ρ L Z a : ℝ}

/-- The scale at which the remote point lies need not be bounded.
Both errors are charged at the scale of the local averaging cell. -/
structure Budget (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ L : ℝ) (i : ℕ) (δ : ℝ) : Prop where
  pair : δ ≤ L * boxDensity ν (2^i)
  visit : ((2:ℝ)^i)^3 * δ ≤ L * boxDensity ν (2^i) * duration ν ρ i

theorem budget (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (hL : 0 < L) (i : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → Budget ν ρ L i δ := by
  have hr := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
  have ht := duration_pos hν ρ i
  refine ⟨min (L * boxDensity ν (2^i))
    (L * boxDensity ν (2^i) * duration ν ρ i / ((2:ℝ)^i)^3),by positivity,?_⟩
  intro δ _ hd
  exact ⟨(le_min_iff.mp hd).1,(le_div_iff₀' (by positivity)).mp (le_min_iff.mp hd).2⟩

theorem column (hν : IsFreeBoundaryState betaChi ν) (hc : Column ν ρ k Z)
    (hx : x ∈ block o i) (ht : (2:ℝ)^(i-k) ≤ dist t x)
    (hd : Z * boxDensity ν (radius (t-x)) ≤ L * boxDensity ν (2^i))
    (he : Budget ν ρ L i δ)
    (hp : J.pair x t ≤ twoPoint ν (x-t) + δ)
    (hv : ∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z + δ) :
    J.pair x t ≤ 2 * L * boxDensity ν (2^i) ∧
    ∑ z ∈ block o i, J.visit x t z ≤ 2 * L * boxDensity ν (2^i) * duration ν ρ i := by
  obtain ⟨hu,hw⟩ := hc (J := lattice hν) hx ht (lattice_pair hν _ _).le
    (fun z _ => (lattice_visit hν x t z).le)
  rw [lattice_pair] at hu
  simp_rw [lattice_visit] at hw
  refine ⟨hp.trans ((add_le_add (hu.trans hd) he.pair).trans_eq (by ring)),
    (Finset.sum_le_sum hv).trans ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,block_card]
  exact (add_le_add (hw.trans (mul_le_mul_of_nonneg_right hd (duration_pos hν _ _).le))
    he.visit).trans_eq (by ring)

theorem average (hν : IsFreeBoundaryState betaChi ν) (hc : Column ν ρ k Z)
    (h : Interior ν J A δ) (hb : block o i ⊆ A) (hx : x ∈ block o i)
    (ha : 0 ≤ a) (w : Site) (ht : (2:ℝ)^(i-k) ≤ dist t x)
    (hd : Z * boxDensity ν (radius (t-x)) ≤ L * boxDensity ν (2^i))
    (he : Budget ν ρ L i δ)
    (hp : J.pair x t ≤ twoPoint ν (x-t) + δ)
    (hv : ∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z + δ) :
    a * J.visit x w t ≤
      2048 * L / ((2:ℝ)^i)^3 * charge J w a (duration ν ρ i) (block o i) x := by
  obtain ⟨hp',hv'⟩ := column hν hc hx ht hd he hp hv
  let B := block o i
  have hl : boxSum ν (2^i) ≤ 1024 * ∑ z ∈ B, J.pair x z := by
    have hg := Finset.sum_le_sum (s := B) fun z hz => h.lower x (hb hx) z (hb hz)
    rw [← Finset.sum_div] at hg
    unfold B at hg ⊢
    unfold block at hx hg ⊢
    linarith only [hg,row_lower hν hx]
  have ht' := Finset.sum_le_sum (s := B) fun z _ => triangle J x w t z
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at ht'
  have he' := mul_le_mul_of_nonneg_left hp'
    (Finset.sum_nonneg (s := B) (fun z _ => show 0 ≤ J.visit x w z from J.nonneg _))
  have hu' := mul_le_mul_of_nonneg_right hv' (show 0 ≤ J.pair x w from J.nonneg _)
  have hs := ht'.trans (add_le_add he' hu')
  have hm : 0 ≤ J.visit x w t := J.nonneg _
  have hh : 2048 * L / ((2:ℝ)^i)^3 =
      1024 * (2 * L) * (boxDensity ν (2^i) / boxSum ν (2^i)) := by
    rw [boxDensity,Nat.cast_pow,Nat.cast_ofNat]
    have hq := boxSum_pos hν (2^i)
    field_simp
    ring
  rw [hh,charge,← Finset.mul_sum]
  apply le_of_mul_le_mul_right _ (boxSum_pos hν (2^i))
  field_simp [show 0 < boxSum ν (2^i) from boxSum_pos hν _]
  unfold B at *
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg ha hm),
    mul_le_mul_of_nonneg_left hs ha]

theorem visit_due (hν : IsFreeBoundaryState betaChi ν) (hc : Column ν ρ k Z)
    (hZ : 0 ≤ Z) (h : Interior ν J A δ) (hb : block o i ⊆ A) (ha : 0 ≤ a) (w : Site)
    (hx : x ∈ block o i) (ht : t ∈ block o i) (hd : (2:ℝ)^(i-k) ≤ dist t x)
    (he : Budget ν ρ (Z * ((2:ℝ)^k)^3) i δ) :
    a * J.visit x w t ≤ 2048 * Z * ((2:ℝ)^k)^3 * width ν ρ i *
      due J w a (duration ν ρ i) (block o i) x := by
  have hu := density_inside hν hx ht hd
  have hd' : Z * boxDensity ν (radius (t-x)) ≤
      (Z * ((2:ℝ)^k)^3) * boxDensity ν (2^i) := by
    conv_rhs => rw [boxDensity,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hZ
    exact ((div_le_iff₀ (boxSum_pos hν _)).mp hu).trans_eq (by ring)
  have hw := width_pos hν ρ i
  refine (average hν hc h hb hx ha w hd hd' he
    (h.pair x (hb hx) t (hb ht)) (fun z hz => h.visit x (hb hx) t (hb ht) z (hb hz))).trans_eq ?_
  rw [due]
  unfold duration
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
