module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Width
import Mathlib.Tactic.Linarith

/-! Increasing the depth and moving the strip edges inward gives
strict nesting of the two remaining components. With the opposite
motion of the edges the unmeasured part is strictly nested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set

structure Rising (I : Set ℝ) (d : ℝ → ℂ → ℝ) : Prop where
  continuous : ∀ r ∈ I, Continuous (d r)
  bounded : ∀ r ∈ I, Bornology.IsBounded {z | 0 < d r z}
  grows : ∀ r ∈ I, ∀ s ∈ I, r < s → ∀ z, d r z < d s z

variable {I : Set ℝ} {a b δ : ℝ} {d e : ℝ → ℂ → ℝ} {f : ℂ → ℝ} {h : ℝ → ℝ}

theorem Rising.min (hd : Rising I d) (he : Rising I e) :
    Rising I (fun r z => min (d r z) (e r z)) where
  continuous r hr := (hd.continuous r hr).min (he.continuous r hr)
  bounded r hr := (hd.bounded r hr).subset fun z hz =>
    (lt_min_iff.mp (show 0 < Min.min (d r z) (e r z) from hz)).1
  grows r hr s hs hrs z := by
    exact lt_min ((min_le_left _ _).trans_lt (hd.grows r hr s hs hrs z))
      ((min_le_right _ _).trans_lt (he.grows r hr s hs hrs z))

theorem Rising.max (hd : Rising I d) (he : Rising I e) :
    Rising I (fun r z => max (d r z) (e r z)) where
  continuous r hr := (hd.continuous r hr).max (he.continuous r hr)
  bounded r hr := ((hd.bounded r hr).union (he.bounded r hr)).subset fun z hz =>
    lt_max_iff.mp (show 0 < Max.max (d r z) (e r z) from hz)
  grows r hr s hs hrs z := by
    exact max_lt ((hd.grows r hr s hs hrs z).trans_le (le_max_left _ _))
      ((he.grows r hr s hs hrs z).trans_le (le_max_right _ _))

theorem Rising.rest_nested (hd : Rising I d) (hf : Continuous f)
    (hn : ∀ r ∈ I, ∃ z, 0 < d r z ∧ b ≤ f z) :
    Nested I (-b) (-a) (fun r s => rest (d r) f (-s)) where
  bounded r hr _ _ := (hd.bounded r hr).subset fun _ hz => hz.1
  opened r hr _ _ := rest_open (hd.continuous r hr) hf _
  point r hr w hw := by
    obtain ⟨z,hz,hz'⟩ := hn r hr
    exact ⟨z,hz,lt_of_lt_of_le (by linarith only [hw.1] : -w < b) hz'⟩
  mono _ _ := by
    intro _ _ _ _ hu _ hz
    exact ⟨hz.1,(neg_le_neg hu).trans_lt hz.2⟩
  inside r hr s hs hrs u _ v _ huv z hz := by
    have h₁ : closure (rest (d r) f (-u)) ⊆ {z | 0 ≤ d r z} ∩ {z | -u ≤ f z} :=
      closure_minimal (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
        ((isClosed_le continuous_const (hd.continuous r hr)).inter (isClosed_le continuous_const hf))
    obtain ⟨ha,hb⟩ := h₁ hz
    exact ⟨lt_of_le_of_lt ha (hd.grows r hr s hs hrs z),(neg_lt_neg huv).trans_le hb⟩

theorem Rising.unread_nested (hd : Rising I d) (hf : Continuous f) (hh : StrictAntiOn h I)
    (hn : ∀ r ∈ I, ∃ z, 0 < d r z ∧ h r < f z) :
    Nested I a b (fun r s => unread (d r) f δ s (h r)) where
  bounded r hr _ _ := (hd.bounded r hr).subset fun _ hz => hz.1
  opened r hr _ _ := unread_open (hd.continuous r hr) hf _ _ _
  point r hr _ _ := by
    obtain ⟨z,hu,hv⟩ := hn r hr
    exact ⟨z,hu,Or.inr (Or.inl hv)⟩
  mono _ _ := by
    rintro _ _ _ _ hu _ ⟨hz,he⟩
    exact ⟨hz,he.imp (fun h => h.trans_le hu) id⟩
  inside r hr s hs hrs u _ v _ huv z hz := by
    have h₁ : closure (unread (d r) f δ u (h r)) ⊆
        {z | 0 ≤ d r z} ∩ ({z | f z ≤ u} ∪ ({z | h r ≤ f z} ∪ {z | 8*δ ≤ d r z})) := by
      refine closure_minimal ?_ ((isClosed_le continuous_const (hd.continuous r hr)).inter
        ((isClosed_le hf continuous_const).union ((isClosed_le continuous_const hf).union
          (isClosed_le continuous_const (hd.continuous r hr)))))
      rintro _ ⟨hp,ht⟩
      exact ⟨hp.le,ht.imp (fun h => h.le) (fun h => h.imp (fun e => e.le) fun e => e.le)⟩
    have h₀ := hd.grows r hr s hs hrs z
    obtain ⟨ha,hb⟩ := h₁ hz
    refine ⟨lt_of_le_of_lt ha h₀,?_⟩
    rcases hb with ht|ht|ht
    · exact Or.inl (lt_of_le_of_lt ht huv)
    · exact Or.inr (Or.inl ((hh hr hs hrs).trans_le ht))
    exact Or.inr (Or.inr (lt_of_le_of_lt ht h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
