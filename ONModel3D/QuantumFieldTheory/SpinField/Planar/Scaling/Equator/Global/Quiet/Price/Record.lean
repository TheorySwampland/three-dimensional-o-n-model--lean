module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut
import UniqueCFT.Entropy.Inner.Crown.Average
import Mathlib.Tactic.Linarith

/-! Cut the base across a common slit. Only the three separated pairs
use mutual information after a record. The remaining conditional
information at all ends is evaluated in the original unmeasured state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse
open Loop.Probe.Straight.Crown (Localized frame_limit)
open UniqueCFT.Geometry.Crown.Layout (integrable_cmi)

variable {Ω A B T K W U Y : Finset Sweep.Site} {F : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {c : ℝ}

private theorem finite (hl : Law Ω F)
    (ha : A ⊆ Ω) (hb : B ⊆ Ω) (ht : T ⊆ Ω)
    (hat : Disjoint A T) (hab : Disjoint A B) (htb : Disjoint T B)
    (hw : W ⊆ B) (hk : K ⊆ B \ W) (hu : U ⊆ W) (hy : Y ⊆ B \ W)
    (h₀ : Budget Ω F (A ∪ K) (T ∪ ((B \ W) \ K)) c)
    (h₁ : Budget Ω F (W \ U) (Ω \ (T ∪ B)) c)
    (h₂ : Budget Ω F U (A ∪ T ∪ ((B \ W) \ Y)) c) :
    cmi (F ∅) A B T ≤ 3*c + cmi (F ∅) A (T ∪ (B \ Y)) Y := by
  have hY := hy.trans (Finset.sdiff_subset.trans hb)
  have i₀ := h₀.bound ∅ (Finset.empty_subset _)
  have i₁ := h₁.bound Y hY
  have i₂ := h₂.bound Y hY
  rw [Finset.sdiff_empty,Finset.sdiff_empty] at i₀
  rw [Finset.sdiff_eq_self_of_disjoint (by grind [Finset.disjoint_left] : Disjoint (W \ U) Y),
    Finset.sdiff_eq_self_of_disjoint
      (by grind [Finset.disjoint_left] : Disjoint (Ω \ (T ∪ B)) Y)] at i₁
  rw [Finset.sdiff_eq_self_of_disjoint (by grind [Finset.disjoint_left] : Disjoint U Y),
    Finset.sdiff_eq_self_of_disjoint
      (by grind [Finset.disjoint_left] : Disjoint (A ∪ T ∪ ((B \ W) \ Y)) Y)] at i₂
  have h := Rim.Cut.estimate hl ha ht hb hat hab htb hw hk rfl hy
    (Finset.empty_subset _) disjoint_bot_right hu i₀
    (by simpa only [Finset.union_empty] using i₁)
    (by simpa only [Finset.union_empty] using i₂)
  simpa only [Finset.union_empty,show ∀ Z, cmi (F ∅) A Z ∅ = 0 from
    fun _ => by simp [cmi],add_zero] using h

section

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ} {n : ℕ}
    {V : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {P H Q D E X L : Set ℂ}

theorem record (h : Tube.Box S V R) (hs : SiteBound S M) (hc : 0 ≤ C)
    (hr : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound V R ω C d) (hn : 1 ≤ n)
    (ha : Sweep.Window P) (hb : Sweep.Window H) (ht : Sweep.Window Q)
    (hy : Sweep.Window L) (hat : Disjoint P Q) (hab : Disjoint P H) (htb : Disjoint Q H)
    (hw : D ⊆ H) (hk : E ⊆ H \ D) (hu : X ⊆ D) (hl : L ⊆ H \ D)
    (h₀ : Localized n (P ∪ E) (Q ∪ ((H \ D) \ E)))
    (h₁ : Localized n (D \ X) (Q ∪ H)ᶜ)
    (h₂ : Localized n X (P ∪ Q ∪ ((H \ D) \ L))) :
    Arm.Slot.charge S P H Q ≤ 3 * Loop.Probe.Straight.Crown.charge n M C d +
      Arm.Slot.charge S P (Q ∪ (H \ L)) L := by
  let c := Loop.Probe.Straight.Crown.charge n M C d
  have hj := ht.union (hb.sdiff hy)
  have hi := integrable_cmi S ha hj hy
  have hz : Integrable (fun _ => 3*c) Sweep.law := integrable_const _
  refine le_trans (integral_mono_ae (integrable_cmi S ha hb ht) (hz.add hi) ?_) ?_
  · filter_upwards [hr] with ω hω
    apply le_of_tendsto_of_tendsto (frame_limit h ha hb ht ω)
      ((frame_limit h ha hj hy ω).const_add (3*c))
    filter_upwards [h.finite,h₀.budget hn h hs hc hω,h₁.budget hn h hs hc hω,
      h₂.budget hn h hs hc hω] with k hv h0 h1 h2
    have hK := mono (V k) (position ω) hk
    have hL := mono (V k) (position ω) hl
    simp only [clip_compl,clip_union,clip_sdiff] at h0 h1 h2 hK hL ⊢
    exact finite hv (sub _ _ _) (sub _ _ _) (sub _ _ _)
      (disjoint _ _ hat) (disjoint _ _ hab) (disjoint _ _ htb)
      (mono _ _ hw) hK (mono _ _ hu) hL h0 h1 h2
  rw [integral_add' hz hi,integral_const,probReal_univ,one_smul]
  exact le_rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
