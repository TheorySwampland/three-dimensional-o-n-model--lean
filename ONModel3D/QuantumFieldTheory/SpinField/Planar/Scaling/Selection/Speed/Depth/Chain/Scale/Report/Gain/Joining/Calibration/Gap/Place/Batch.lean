module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fold

/-! The direct graph product handles occupied batches and the short
end stretches. The terminal index itself has no further translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Finset
open Network.Flow.Slot (Mass)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} {m r a c : ℕ} {K ρ : ℝ}

theorem Available.direct (Z : Tests Ω A E m) (r : ℕ) (W : ℕ → ℝ) (a c : ℕ)
    (T : E →L[ℝ] E) (ht : ∀ ω x, Z.read ω a x = Z.read ω c (T x))
    (hb : ∀ x, W c * ‖T x‖ ≤ K * (W a * ‖x‖)) : Available Z r W a c K := by
  refine ⟨Pass.join T,fun ω x => ?_,hb⟩
  simp only [Pass.join,_root_.zero_apply,mul_zero,sum_const_zero,add_zero,ht]

namespace Fan

variable {κ : Type} {F : Frame κ} {M N n L : ℕ} {u : ℝ} {Y : Fan F m M N n u}
    {η : Wide} {hA : 1 ≤ F.protect} {V : Fin n → Mass F u}
    {Z : Tests Ω A (Mass F u) m}

def Reads (Y : Fan F m M N n u) (η : Wide) (hA : 1 ≤ F.protect)
    (V : Fin n → Mass F u) (Z : Tests Ω A (Mass F u) m) : Prop :=
  ∀ a c s (hs : Span Y.bin M N a c s) (_ : Margin Y.bin N (univ.erase Y.k) a c s)
    (hk : Y.k ∉ s) (ha : a ≤ M), ∀ ω x,
      Z.read ω a x = Z.read ω c (Y.attach hs hk ha η hA V x)

variable (h : Y.Reads η hA V Z) (hρ : 1 ≤ ρ) (hK : fee F η ρ L ≤ K)
include h hρ hK

theorem batch (r : ℕ) (hL : N-M+2 ≤ L)
    (a c : ℕ) (s : Finset (Fin n)) (hn : s.Nonempty) (hs : Span Y.bin M N a c s)
    (he : Margin Y.bin N (univ.erase Y.k) a c s) (hc : c ≤ a+s.card+(N-M)+1) :
    Available Z r (fun j => ρ^j) a c (K^s.card * ∏ i ∈ s, Y.attached η V i) := by
  obtain ⟨i,hi⟩ := hn
  have ha := (hs.lower i hi).trans (Y.b.cap _)
  have hk : Y.k ∉ s := fun e => notMem_erase _ _ (he.subset e)
  have hh := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  have he' : c-a ≤ L*s.card := by
    have hle := Nat.mul_le_mul_right s.card hL
    have hle' := Nat.mul_le_mul_left (N-M+1) (show 1 ≤ s.card from hh)
    rw [Nat.add_mul] at hle
    simp only [Nat.mul_one,Nat.add_mul,Nat.one_mul] at hle'
    omega
  have hu := zero_le_one.trans (fee_one Y.b.base.le η hρ L)
  refine (Available.direct Z r _ _ _ _ (h _ _ _ hs he hk ha)
    (Y.weighted hs hk ha η hA V hρ)).mono (pow_nonneg (zero_le_one.trans hρ) _) ?_
  exact mul_le_mul_of_nonneg_right
    ((fee_le Y.b.base.le η hρ hh he').trans (pow_le_pow_left₀ hu hK _))
    (prod_nonneg fun i _ => Y.attached_nonneg η V i)

theorem short (r : ℕ) (a c : ℕ) (hs : Span Y.bin M N a c ∅)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅) (hc : c-a ≤ L) :
    Available Z r (fun j => ρ^j) a c K := by
  have hp := zero_le_one.trans hρ
  rcases hs.start with ha|ha
  · have hw := Y.weighted hs (notMem_empty _) ha η hA V hρ
    simp only [prod_empty,mul_one] at hw
    refine (Available.direct Z r _ _ _ _ (h _ _ _ hs he (notMem_empty _) ha) hw).mono
      (pow_nonneg hp _) (le_trans ?_ hK)
    simpa only [Nat.mul_one,pow_one] using
      (fee_le Y.b.base.le η hρ (k := 1) Nat.one_pos (by simpa only [Nat.mul_one] using hc))
  have hx : c = a := by have := hs.stop; have := hs.mono; have := Y.b.terminal; omega
  subst c
  refine Available.direct Z r _ _ _ 1 (fun _ _ => rfl) fun x => ?_
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp _) (norm_nonneg _))
    ((fee_one Y.b.base.le η hρ L).trans hK)

end Fan
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
