module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limits keep the projections on finite words. If the vectors tend to
their averages over one letter, then the limit does not depend on this
letter. The lower bound of the letter laws is used only here. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert Sample)
open LocalTest (condition condition_le condition_twice condition_expand)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {V : ∀ i, Hilbert (p i)} {W : Hilbert q}

theorem average_word (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (x : ↥S → A) (f : Hilbert q) :
    (Hilbert.sample q hq).average S x f = (entries q S x)⁻¹ * ⟪(Hilbert.tests q).word S x,f⟫ := rfl

theorem localize_expand (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q) :
    (Hilbert.sample q hq).localize S f = (Hilbert.tests q).expand S fun x =>
      (entries q S x)⁻¹ * ⟪(Hilbert.tests q).word S x,f⟫ :=
  (Hilbert.sample q hq).localize_apply S f

theorem localize_le (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q) :
    ‖(Hilbert.sample q hq).localize S f‖ ≤ ‖f‖ := (Hilbert.sample q hq).localize_norm S f

theorem Follows.localize (hp : Words l p q) (h₀ : ∀ i S x, 0 < entries (p i) S x)
    (h₁ : ∀ S x, 0 < entries q S x) (h : Follows l p q V W) (S : Finset Site) :
    Follows l p q (fun i => (Hilbert.sample (p i) (h₀ i)).localize S (V i))
      ((Hilbert.sample q h₁).localize S W) := by
  simp only [localize_expand]
  exact follows_expand fun x => ((hp S x).inv₀ (h₁ S x).ne').mul ((follows_word S x).inner hp h)

/-- The limit does not depend on the letter at i₀. -/
theorem Follows.fixed [l.NeBot] {κ : ℝ} (hκ : 0 < κ) (h₀ : ∀ i, Lower (p i) κ)
    (hp : Words l p q) (h₁ : ∀ S x, 0 < entries q S x) (h : Follows l p q V W) {i₀ : Site}
    (hv : Tendsto (fun i => ‖V i - condition (p i) i₀ (V i)‖) l (𝓝 0)) : condition q i₀ W = W := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hpos (i : ι) : ∀ S x, 0 < entries (p i) S x := Meet.Reading.positive (h₀ i) hκ
  let P (S : Finset Site) := (Hilbert.sample q h₁).localize S
  have hb (S : Finset Site) : Real.sqrt κ * ‖W - P (S \ {i₀}) W‖ ≤ ‖W - P S W‖ := by
    have t₁ := ((h.sub (h.localize hp hpos h₁ (S \ {i₀}))).norm hp).const_mul (Real.sqrt κ)
    have t₂ := (h.sub (h.localize hp hpos h₁ S)).norm hp
    have t₃ := t₂.add (hv.const_mul (2*Real.sqrt κ + 2))
    rw [mul_zero,add_zero] at t₃
    refine le_of_tendsto_of_tendsto' t₁ t₃ fun i => ?_
    let Q := Hilbert.sample (p i) (hpos i)
    let f := V i
    let g := condition (p i) i₀ f
    have e₁ : Real.sqrt κ * ‖g - Q.localize (S \ {i₀}) g‖ ≤ ‖g - Q.localize S g‖ := by
      have := excise_bound hκ (h₀ i) {i₀} g (fun j hj => by
        rw [mem_singleton.mp hj]
        exact condition_twice i₀ f) S
      rwa [card_singleton,pow_one] at this
    have e₂ (T : Finset Site) : ‖(f - Q.localize T f) - (g - Q.localize T g)‖ ≤ 2*‖f - g‖ := by
      have he : (f - Q.localize T f) - (g - Q.localize T g) = (f - g) - Q.localize T (f - g) := by
        rw [map_sub]
        abel
      rw [he,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (localize_le (hpos i) T _))
    have e₃ := (norm_sub_norm_le _ _).trans (e₂ (S \ {i₀}))
    have e₄ := (norm_sub_norm_le (g - Q.localize S g) (f - Q.localize S f)).trans_eq (norm_sub_rev _ _)
    have e₅ := mul_le_mul_of_nonneg_left e₃ hs.le
    have e₆ := e₄.trans (e₂ S)
    change Real.sqrt κ * ‖f - Q.localize (S \ {i₀}) f‖ ≤ ‖f - Q.localize S f‖ + (2*Real.sqrt κ+2)*‖f - g‖
    linarith only [e₁,e₅,e₆]
  have ht := full_localize h₁ W
  have hz : Tendsto (fun n => ‖W - P (box n) W‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := W)).sub ht
    rw [sub_self] at this
    simpa only [norm_zero] using this.norm
  have hl : Tendsto (fun n => P (box n \ {i₀}) W) atTop (𝓝 W) := by
    have h₂ : Tendsto (fun n => W - P (box n \ {i₀}) W) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa only [mul_zero] using hz.const_mul (Real.sqrt κ)⁻¹)
      rw [le_inv_mul_iff₀ hs]
      exact hb (box n)
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := W)).sub h₂
  refine tendsto_nhds_unique (((condition q i₀).continuous.tendsto _).comp hl) (hl.congr fun n => ?_)
  rw [Function.comp_apply]
  simp only [P,localize_expand]
  exact (condition_expand (by simp) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
