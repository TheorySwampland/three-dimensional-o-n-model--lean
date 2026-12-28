module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! Actual free-graph bridge masses at a fixed temperature. Every
spatial word includes both endpoints. The charges in the central
window are two independently summed negative labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Critical.Drop (axial)
open NonGaussian (betaChi)
open scoped ENNReal

/-- The ordinary axial correlation at one dyadic radius. -/
abbrev g (β : ℝ) (i : ℕ) := axial (XY.freeState β) (2^i)

/-- Ordinary bridge mass of a visit to the cube of radius t about z.
A pair outside the finite region has zero mass. -/
def hit {β : ℝ} (hb : 0 ≤ β) (N t : ℕ) (z : Site) (e : Site × Site) : ℝ := by
  classical
  exact if he : e.1 ∈ box N ∧ e.2 ∈ box N then
    (tested (freeGraph hb (box N)) 1 ⟨e.1,he.1⟩ ⟨e.2,he.2⟩
      (fun w => if ∃ x ∈ w, x.val - z ∈ box t then 1 else 0)).toReal
    else 0

/-- Both ordinary endpoints have prescribed separation from the
visited cube. The normalization below still counts all pairs. -/
def ends (a A : ℝ) (j : ℕ) (z : Site) : Finset (Site × Site) :=
  (box (2^j) ×ˢ box (2^j)).filter fun e =>
    ‖e.1-z‖ ∈ Set.Icc (a * 2^j) (A * 2^j) ∧ ‖e.2-z‖ ∈ Set.Icc (a * 2^j) (A * 2^j)

def meanHit {β : ℝ} (hb : 0 ≤ β) (a A : ℝ) (N t j : ℕ) (z : Site) : ℝ :=
  (∑ e ∈ ends a A j z, hit hb N t z e) / ((box (2^j) ×ˢ box (2^j)).card : ℝ)

/-- The all-lattice four-point measurement after the two arms have
been split, with the negative charges averaged on the triple cube. -/
def splitPair (β : ℝ) (t : ℕ) (z : Site) (e : Site × Site) : ℝ :=
  (∑ x ∈ box (3*t), ∑ y ∈ box (3*t),
    fourPoint (XY.freeState β) e.1 e.2 (z+x) (z+y)) / ((box (3*t)).card : ℝ)^2

variable {β a A : ℝ} {N t i j : ℕ} {z : Site} {e : Site × Site}

theorem hit_nonneg (hb : 0 ≤ β) : 0 ≤ hit hb N t z e := by
  unfold hit
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem hit_le (hb : 0 ≤ β) : hit hb N t z e ≤ freeResponse hb (box N) e.1 e.2 := by
  unfold hit freeResponse
  split
  · next h =>
    let G := freeGraph hb (box N)
    let x : ↥(box N) := ⟨e.1,h.1⟩
    let y : ↥(box N) := ⟨e.2,h.2⟩
    have ht := ordinary_total G (q := 1) zero_le_one x y
    rw [← ENNReal.toReal_ofReal (response_nonneg G 1 x y)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans ?_ ht.le)
    apply tsum_le_tsum
    intro w
    dsimp only
    split
    · rw [one_mul]
    · rw [zero_mul]; exact zero_le
  · rfl

theorem splitPair_nonneg (hb : 0 ≤ β) : 0 ≤ splitPair β t z e :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    fourPoint_nonneg hb _ _ _ _) (sq_nonneg _)

/-- Pointwise bounds on each admissible endpoint pair control the
mean, including the case where no pair meets the separation test. -/
theorem meanHit_bound (hb : 0 ≤ β) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : ∀ e ∈ ends a A j z, hit hb N t z e ^ 2 * U ≤ V) :
    meanHit hb a A N t j z ^ 2 * U ≤ V := by
  let F := ends a A j z
  let E := box (2^j) ×ˢ box (2^j)
  have hn : 0 ≤ meanHit hb a A N t j z :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hit_nonneg hb) (Nat.cast_nonneg _)
  rcases F.eq_empty_or_nonempty with hF | hF
  · change ends a A j z = ∅ at hF
    simpa only [meanHit,hF,Finset.sum_empty,zero_div,sq,zero_mul] using hV
  obtain ⟨e,he,hm⟩ := F.exists_max_image (hit hb N t z) hF
  have hc : (F.card : ℝ) ≤ E.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hp : 0 < (E.card : ℝ) :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hF)).trans_le hc
  have hl : meanHit hb a A N t j z ≤ hit hb N t z e := by
    apply (div_le_iff₀' hp).mpr
    exact (Finset.sum_le_card_nsmul _ _ _ hm).trans
      ((nsmul_eq_mul ..).le.trans (mul_le_mul_of_nonneg_right hc (hit_nonneg hb)))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hl 2) hU).trans (h e he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
