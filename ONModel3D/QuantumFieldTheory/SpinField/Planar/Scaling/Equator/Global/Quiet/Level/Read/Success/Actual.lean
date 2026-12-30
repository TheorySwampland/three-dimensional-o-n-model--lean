module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Digit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The classical part of the two readings is paid for at a
chosen threshold by the successful mass and the mean excess of
the true information density in the original cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Real MeasureTheory
open Equator.Prior (flat)
open Equator.Prior.Sheet (gain continuous_gain)
open Equator.Prior.Volume (cell Config measurable_cell measurable_slot integrable)
open Equator.Prior.Amplitude.Schmidt (sum_cells)
open Equator.Plane (layer sample)
open Equator.Loop.Time.Light
open UniqueCFT.Entropy

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {hz : Z ⊆ layer n}
    {ha : A ⊆ layer n} {hb : B ⊆ layer n} {Y : Space n k →L[ℂ] Space n k}

def excess (f : Config → ℝ) (V : ℝ) (σ : Config) : ℝ := max 0 (f σ - V)

theorem continuous_excess {f : Config → ℝ} (hf : Continuous f) (V : ℝ) :
    Continuous (excess f V) := continuous_const.max (hf.sub continuous_const)

private theorem cell_pay {f : Config → ℝ} (hf : Continuous f) (V : ℝ)
    (p : Register k Z) {q g : ℝ} (hq : 0 ≤ q) (hp : q ≤ prob n p)
    (hg : ∀ σ, cell k Z σ = p → 0 < prob n p → g ≤ f σ + wiggle n k) :
    q*g ≤ q*(V + wiggle n k) +
      ∫ σ in cell k Z ⁻¹' {p}, excess f V σ ∂(sample n).toMeasure := by
  rcases hq.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add]
    exact integral_nonneg fun _ => le_max_left _ _
  let W := max 0 (g - (V + wiggle n k))
  have he : q*g ≤ q*(V + wiggle n k) + prob n p*W := by
    rw [← sub_le_iff_le_add',← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hq).trans
      (mul_le_mul_of_nonneg_right hp (le_max_left _ _))
  refine he.trans (add_le_add le_rfl ?_)
  rw [prob_eq,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn
    (integrable (continuous_excess hf V) _).integrableOn (measurable_slot ..) fun σ hσ => ?_
  exact max_le_max le_rfl (by linarith only [hg σ hσ (h.trans_le hp)])

def classCost (ha : A ⊆ layer n) (hb : B ⊆ layer n) (x : Space n k) : ℝ :=
  Event.classicalInfo x (fun i => port k ha i x) (fun j => port k hb j x)
    (fun i j => port k hb j (port k ha i x))

private theorem row_cost (hd : Disjoint A B) (hl : Disjoint Z A) (hr : Disjoint Z B)
    (hY : ‖Y‖ ≤ 1) (hZ : Y ∈ (part k hz).commutant)
    (hA : Y ∈ (part k ha).commutant) (hB : Y ∈ (part k hb).commutant)
    (V : ℝ) (z : Register k Z) :
    classCost ha hb (port k hz z (Y (vacuum n k))) ≤
      ‖port k hz z (Y (vacuum n k))‖^2 * (3*V + wiggle n k) +
       2*exp (-V) * ‖port k hz z (vacuum n k)‖^2 +
       ∑ i, ∑ j, ∫ σ in cell k (Z ∪ A ∪ B) ⁻¹'
        {together (Finset.disjoint_union_left.mpr ⟨hr,hd⟩) (together hl z i) j},
          excess (gain n (flat Z) (flat A) (flat B)) V σ ∂(sample n).toMeasure := by
  let a := rows ha hb hd (port k hz z (Y (vacuum n k)))
  let b := rows ha hb hd (port k hz z (vacuum n k))
  have h : a.Under b := by
    unfold a
    rw [port_apply hZ]
    exact rows_under hd hY hA hB _
  let d := Finset.disjoint_union_left.mpr ⟨hr,hd⟩
  let f := gain n (flat Z) (flat A) (flat B)
  let I (p : Register k (Z ∪ A ∪ B)) :=
    ∫ σ in cell k (Z ∪ A ∪ B) ⁻¹' {p}, excess f V σ ∂(sample n).toMeasure
  have hg (i j) : ‖a.both i j‖^2 * b.point i j ≤ ‖a.both i j‖^2 * (V + wiggle n k) +
      I (together d (together hl z i) j) := by
    refine cell_pay (f := f) continuous_gain V (together d (together hl z i) j) (sq_nonneg _) ((h i j).trans_eq ?_) ?_
    · rw [← port_prob (Finset.union_subset (Finset.union_subset hz ha) hb),
        together_port (Finset.union_subset hz ha) hb,together_port hz ha]
      rfl
    intro σ hσ hp
    have hσ' : σ ∈ cell k (Z ∪ A ∪ B) ⁻¹' {together d (together hl z i) j} := hσ
    rw [together_slot,together_slot] at hσ'
    rw [← hσ] at hp
    have hs := cell_bound ha hb hd hz hl hr hp
    rw [show cell k Z σ = z from hσ'.1.1,show cell k A σ = i from hσ'.1.2,
      show cell k B σ = j from hσ'.2] at hs
    exact hs
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hg i j
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,a.row,a.first] at he
  change Event.classicalInfo a.base a.left a.right a.both ≤
    ‖a.base‖^2 * (3*V + wiggle n k) + 2*exp (-V) * ‖b.base‖^2 +
      ∑ i, ∑ j, I (together d (together hl z i) j)
  linarith only [Rows.compare h V,he]

theorem actual (hd : Disjoint A B) (hl : Disjoint Z A) (hr : Disjoint Z B)
    (hY : ‖Y‖ ≤ 1) (hZ : Y ∈ (part k hz).commutant)
    (hA : Y ∈ (part k ha).commutant) (hB : Y ∈ (part k hb).commutant) (V : ℝ) :
    (∑ z, classCost ha hb (port k hz z (Y (vacuum n k)))) ≤
      ‖Y (vacuum n k)‖^2 * (3*V + wiggle n k) + 2*exp (-V) +
      ∫ σ, excess (gain n (flat Z) (flat A) (flat B)) V σ ∂(sample n).toMeasure := by
  refine (Finset.sum_le_sum fun z _ => row_cost hd hl hr hY hZ hA hB V z).trans_eq ?_
  have hn : ‖vacuum n k‖ = 1 := Wave.norm_full _ _
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,port_sq,hn,one_pow,mul_one]
  let d := Finset.disjoint_union_left.mpr ⟨hr,hd⟩
  let f := gain n (flat Z) (flat A) (flat B)
  let I (p : Register k (Z ∪ A ∪ B)) :=
    ∫ σ in cell k (Z ∪ A ∪ B) ⁻¹' {p}, excess f V σ ∂(sample n).toMeasure
  congr 1
  exact (together_sum hl (fun p => ∑ j, I (together d p j))).trans
    ((together_sum d I).trans ((sum_cells (measurable_cell k (Z ∪ A ∪ B)))
      (integrable (continuous_excess (show Continuous f from continuous_gain) V)
        (sample n).toMeasure)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
