module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.RestoreWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Average

/-! Local comparisons for the two changes of magnetic supports in one
restoration step. The unbounded prediction remainder only sees exterior
sites. The bounded truncation may be paired with the entire product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

theorem PacketSquare.bounded (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    (hX : IsBoundedObservable X) (hU : 0 ≤ U) (hu : ∀ σ, |X σ| ≤ U)
    {u A : Fin n → ℝ} (hy : Envelope b R x Y g u A) (l : Fin n → Fin 2) :
    |packetMoment ν X z b l x Y g| ≤ U * (Real.sqrt L * windowCost d u A) := by
  have h := hX.translate x
  have hi := (h.mul h).integrable ν
  simp only [← sq] at hi
  refine hsq.cauchy hL hU hi ?_ hy l
  refine (integral_mono hi (integrable_const (U^2)) ?_).trans_eq ?_
  · intro σ
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu _) _
  · simp

theorem windowCost_full (d M : ℝ) :
    windowCost d (fun _ : Fin n => 1) (fun _ => M) = M ^ n := by
  simp only [windowCost, Real.one_rpow, mul_one, Fin.prod_const]

theorem windowCost_leg_le (i : Fin n) (hd : d < 1) (hM : 0 ≤ M) (hr : 0 < r)
    (hr' : b.val * r ≤ 1) :
    windowCost d (legScale i (b.val * r)) (fun _ => M) ≤ M ^ n * (b.val * r) := by
  rw [windowCost_leg]
  have hp := mul_pos b.property (Nat.cast_pos (α := ℝ) |>.mpr hr)
  have ht := Real.rpow_le_rpow_of_exponent_ge hp hr' (show 1 ≤ 3 - d by linarith)
  rw [Real.rpow_one] at ht
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg hM _)

theorem PacketComparison.finish {r₀ : ℕ} (h : PacketComparison ν z n b R d C r₀)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (ht : r₀ ≤ t) (hb : b.val ≤ 1)
    (hy : Region b R x Y) (hM : 0 ≤ M) (hg : ∀ i y, y ∈ Y i → |g i y| ≤ M)
    (l : Fin n → Fin 2) :
    |packetMoment ν X z b l x Y (cutWeight t x g)| ≤ C * prediction X t * M ^ n := by
  have hp := h t ht X hX hs x Y (cutWeight t x g) l _ _
    (hy.full hb hM (fun i y hm => cutWeight_bound.trans (hg i y hm))) (cutWeight_beyond _ _ _ _)
  rwa [windowCost_full] at hp

theorem PacketComparison.extend {r₀ : ℕ} (h : PacketComparison ν z n b R d C r₀)
    (hC : 0 ≤ C) (hX : IsBoundedObservable X) (hs : DependsOn X (box t : Set Site))
    (ht : r₀ ≤ t) (ht' : t ≤ r) (hr : 0 < r) (hr' : b.val * r ≤ 1)
    (hy : Region b R x Y) (hR : 8 ≤ R) (hd : d < 1) (hM : 0 ≤ M)
    (hg : ∀ i y, y ∈ Y i → |g i y| ≤ M) (l : Fin n → Fin 2) :
    |packetMoment ν X z b l x Y (cutWeight t x g) -
      packetMoment ν X z b l x Y (cutWeight r x g)| ≤
        n * (C * prediction X t * (M ^ n * (b.val * r))) := by
  rw [← cutWeight_cutWeight ht' x g]
  refine packetMoment_change_le hX fun i => ?_
  have hm := hy.change_cut (g := cutWeight t x g) hR hM
    (fun k y hx => cutWeight_bound.trans (hg k y hx)) hr hr' i
  exact (h t ht X hX hs x Y _ l _ _ hm ((cutWeight_beyond t x Y g).change_cut r i)).trans
    (mul_le_mul_of_nonneg_left (windowCost_leg_le i hd hM hr hr')
      (mul_nonneg hC (prediction_nonneg X t)))

theorem PacketSquare.restore (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    (hX : IsBoundedObservable X) (hU : 0 ≤ U) (hu : ∀ σ, |X σ| ≤ U)
    (hr : 0 < r) (hr' : b.val * r ≤ 1)
    (hy : Region b R x Y) (hR : 8 ≤ R) (hd : d < 1) (hM : 0 ≤ M)
    (hg : ∀ i y, y ∈ Y i → |g i y| ≤ M) (l : Fin n → Fin 2) :
    |packetMoment ν X z b l x Y (cutWeight r x g) - packetMoment ν X z b l x Y g| ≤
      n * (U * (Real.sqrt L * (M ^ n * (b.val * r)))) := by
  rw [abs_sub_comm]
  refine packetMoment_change_le hX fun i => ?_
  exact (hsq.bounded hL hX hU hu (hy.change_cut hR hM hg hr hr' i) l).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (windowCost_leg_le i hd hM hr hr') (Real.sqrt_nonneg _)) hU)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
