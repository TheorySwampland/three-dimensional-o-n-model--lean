module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Limit

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Exchange

/-! A same-sign exchange absorbs the case in which both labels are supplied by the field. The smallness test uses only two one-arm probabilities and the ordinary zero-field dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Filter NonGaussian NonGaussian.Bridge Arrival Current.Twist.Row

namespace Exterior

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)

private theorem flip (q : I → ℝ) (b v x : I) :
    four G x x b v q = four G v b x x q := Sector.residual_comm G q _ _

theorem same (q : I → ℝ) (b v x : I) :
    four G b b x x q * response G q x v ≤
      2 * (four G v b x x q * response G q x b) := by
  have h := Jump.exchange G q x x b b v
  rwa [flip G q b b x,flip G q b v x,← two_mul] at h

theorem absorb {M : ℝ} (b v x : I)
    (h : four G v b x x 1 ≤ M + four G b b x x 1 * response G 1 v b)
    (hpos : 0 < response G 1 x v)
    (hsmall : 4 * response G 1 x b * response G 1 v b ≤ response G 1 x v) :
    four G v b x x 1 ≤ 2 * M := by
  apply le_of_mul_le_mul_right _ hpos
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right (same G 1 b v x) (response_nonneg G 1 v b),
    mul_le_mul_of_nonneg_left hsmall (four_nonneg G v b x x 1)]

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [Nonempty J]
    (g : Bridge.Graph V E) {S : Finset V} {t : ℝ}

theorem mixed (ht : 0 ≤ t) (P : J → Finset V) (hp : ∀ k, P k ⊆ S)
    (hc : ∀ i ∈ S, ∃ k, i ∈ P k) (x v : V)
    (hpos : 0 < response g 1 x v)
    (hsmall : 4 * Ring.Patch.fixed g x S * Ring.Patch.fixed g v S ≤ response g 1 x v) :
    four (ghost g S ht) (some v) none (some x) (some x) 1 ≤
      2 * ∑ k, four (ghost g (P k) ht) (some v) none (some x) (some x) 1 := by
  let G := ghost g S ht
  have he : response g 1 x v ≤ response G 1 (some x) (some v) := by
    have h := response_mono G erase_le (some x) (some v)
    have hw := response_erase g S ht 1 x v
    rw [mul_one] at hw
    exact hw.ge.trans h
  have hm (y : V) : response G 1 (some y) none ≤ Ring.Patch.fixed g y S :=
    (response_ghost g S ht y).trans_le (magnet_le_fixed g S y ht)
  refine absorb G none (some v) (some x) (mixed_split g ht P hp hc x v)
    (hpos.trans_le he) ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hm x) (by norm_num : (0:ℝ) ≤ 4)) (hm v)
    (response_nonneg ..) (mul_nonneg (by norm_num) ((response_nonneg ..).trans (hm x)))).trans
      (hsmall.trans he)


theorem hard_split (P : J → Finset V) (hp : ∀ k, P k ⊆ S)
    (hc : ∀ i ∈ S, ∃ k, i ∈ P k) (x v : V)
    (hpos : 0 < response g 1 x v)
    (hsmall : 4 * Ring.Patch.fixed g x S * Ring.Patch.fixed g v S ≤ response g 1 x v) :
    hard g S x v ≤ 2 * ∑ k, hard g (P k) x v := by
  refine le_of_tendsto_of_tendsto (limit g S x v)
    ((tendsto_finsetSum Finset.univ (fun k _ => limit g (P k) x v)).const_mul 2) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [ratio_eq _ _ _ _ ht]
  exact mixed g ht P hp hc x v hpos hsmall

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
