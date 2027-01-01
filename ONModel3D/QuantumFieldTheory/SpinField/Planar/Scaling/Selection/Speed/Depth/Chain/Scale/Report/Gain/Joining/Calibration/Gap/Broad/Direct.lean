module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Tests

/-! Charge a direct batch or a short gap by the available product bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network.Flow Finset
open Network.Flow.Slot (Mass)
open Budget (Bounded)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} {m r a c : ℕ} {K B ρ : ℝ}
open Fan
variable {κ : Type} {F : Frame κ} {M N n L : ℕ} {u : ℝ} {Y : Fan F m M N n u}
    {η : Wide} {V : Fin n → Mass F u}
    {Z : Tests Ω A (Mass F u) m}

variable (hB : 1 ≤ B) (h : Runs Y η V Z ρ) (hρ : 1 ≤ ρ) (hK : fee F η ρ L ≤ K)
include hB h hρ hK

theorem batch (r : ℕ) (hL : N-M+2 ≤ L)
    (a c : ℕ) (s : Finset (Fin n)) (hn : s.Nonempty) (hs : Span Y.bin M N a c s)
    (he : Margin Y.bin N (univ.erase Y.k) a c s) (hc : c ≤ a+s.card+(N-M)+1)
    (hb : K^s.card * ∏ i ∈ s, Y.attached η V i ≤ B) :
    Bounded Z r ρ B a c (K^s.card * ∏ i ∈ s, Y.attached η V i) := by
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
  have hac : a < c := by
    have := hs.upper i hi
    have := hs.lower i hi
    have := Y.b.terminal
    omega
  obtain ⟨T,hT,hh₀⟩ := h _ _ _ hs he hk ha hac
  refine Bounded.direct Z r hρ hB hac hb T hT (fun x => ?_)
  refine (hh₀ x).trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (pow_nonneg (zero_le_one.trans hρ) _) (norm_nonneg _)))
  exact mul_le_mul_of_nonneg_right
    ((fee_le Y.b.base.le η hρ hh he').trans (pow_le_pow_left₀ hu hK _))
    (prod_nonneg fun i _ => Y.attached_nonneg η V i)

theorem short (r : ℕ) (a c : ℕ) (hs : Span Y.bin M N a c ∅)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅) (hc : c-a ≤ L) (hb : K ≤ B) :
    Bounded Z r ρ B a c K := by
  have hp := zero_le_one.trans hρ
  rcases hs.mono.eq_or_lt with e|hac
  · subst c
    refine ⟨Pass.join 1,fun ω x => ?_,fun x => ?_,fun w x => ?_⟩
    · simp [Pass.join]
    · exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp _) (norm_nonneg _))
        ((fee_one Y.b.base.le η hρ L).trans hK)
    simp [Pass.join]
  have ha : a ≤ M := by have := hs.start; have := hs.stop; have := Y.b.terminal; omega
  obtain ⟨T,hT,hw⟩ := h _ _ _ hs he (notMem_empty _) ha hac
  simp only [prod_empty,mul_one] at hw
  refine Bounded.direct Z r hρ hB hac hb T hT (fun x => ?_)
  refine (hw x).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hK)
    (mul_nonneg (pow_nonneg hp _) (norm_nonneg _)))
  simpa only [Nat.mul_one,pow_one] using
    (fee_le Y.b.base.le η hρ (k := 1) Nat.one_pos (by simpa only [Nat.mul_one] using hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
