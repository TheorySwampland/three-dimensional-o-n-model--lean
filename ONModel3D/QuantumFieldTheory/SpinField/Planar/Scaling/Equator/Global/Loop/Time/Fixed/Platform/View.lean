module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Definition
import Mathlib.Tactic.Linarith

/-! # Bracket the distant flat part between two shifted corners -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

def roof (k y : ℝ) := {z : ℂ | z.im < y - max z.re 0 * k}

def cost (S : Finset Site → ℝ) (k l q H x y : ℝ) :=
  cutPressure S (W l q H) (roof k y) (Complex.mk x y)

theorem measurable_roof (k y : ℝ) : MeasurableSet (roof k y) :=
  measurableSet_lt Complex.measurable_im
    (measurable_const.sub ((Complex.measurable_re.max measurable_const).mul_const _))

private theorem shifted (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (k l q H x y r : ℝ) :
    cost S k (l-r) (q+r) H (x+r) y =
      cutPressure S (W l q H) ((fun z => z + (r:ℂ)) ⁻¹' roof k y) (Complex.mk x y) := by
  let A := (fun z => z + (r:ℂ)) ⁻¹' roof k y
  have hm' : MeasurableSet A := (measurable_roof ..).preimage (measurable_id'.add_const _)
  have hW (z : ℂ) : z + (r:ℂ) ∈ W (l-r) (q+r) H ↔ z ∈ W l q H := by
    simp only [W,mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      add_zero,show -(l-r) = -l+r by ring,add_lt_add_iff_right]
  let U := window_W l q H
  let V := window_W (l-r) (q+r) H
  have hB := measurable_roof k y
  rw [cost,cutPressure,cutPressure,← finite_pressure hs hm he (clip_window V hB),
    ← finite_pressure hs hm he (clip_window V hB.compl),
    ← finite_pressure hs hm he (clip_window U hm'),
    ← finite_pressure hs hm he (clip_window U hm'.compl),
    show Complex.mk (x+r) y = Complex.mk x y + (r:ℂ) by apply Complex.ext <;> simp]
  rw [pressure_translate (A := A ∩ W l q H) S (r:ℂ) (fun z => and_congr Iff.rfl (hW z)),
    pressure_translate (A := Aᶜ ∩ W l q H) S (r:ℂ) (fun z => and_congr Iff.rfl (hW z))]

theorem Plateau.sandwich (h : Plateau f a b R d e k)
    (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hR : 0 < R) (hk : 0 ≤ k) (hRk : e ≤ k*R)
    (hx : x ∈ Ioc (-l) (-R)) (hy : y ∈ Ico d e) (q H : ℝ) :
    cost S k l q H x y ≤ incoming S f a b l q H (Complex.mk x y) ∧
    incoming S f a b l q H (Complex.mk x y) ≤ cost S k (l-2*R) (q+2*R) H (x+2*R) y := by
  obtain ⟨hd,he'⟩ := h.distant hx.2
  have hz : Complex.mk x y ∈ band f a b l :=
    ⟨⟨hx.1,hx.2.trans_lt (neg_neg_of_pos hR)⟩,by change y ∈ Ico (f a x) (f b x); rwa [hd,he']⟩
  let t := entry f a b l (Complex.mk x y)
  have ht : t ∈ Icc a b := (h.entry_mem hz).1
  have hy' : f t (-R) = y := (h.flat _ ht _ hx.2).symm.trans (h.entry_mem hz).2
  have hy₀ := (h.initial hR).trans hy.1
  rw [shifted hs hm he]
  constructor
  · apply pressure_order hs hm he (window_W ..) (h.toPath.below t) (measurable_roof ..)
    rintro z ⟨hz',_⟩
    change z.im < f t z.re at hz'
    change z.im < y-max z.re 0*k
    rcases le_total z.re 0 with hu|hu
    · rw [max_eq_right hu,zero_mul,sub_zero]
      exact hz'.trans_le ((h.top t ht _).trans_eq hy')
    rw [max_eq_left hu]
    rw [h.slope t ht _ hu] at hz'
    linarith only [hy₀,hz']
  apply pressure_order hs hm he (window_W ..)
    ((measurable_roof k y).preimage (measurable_id'.add_const _)) (h.toPath.below t)
  rintro z ⟨hz',_⟩
  change (z+(↑(2*R):ℂ)).im < y - max (z+(↑(2*R):ℂ)).re 0*k at hz'
  rw [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re] at hz'
  change z.im < f t z.re
  rcases le_total z.re (-R) with hu|hu
  · rw [h.flat _ ht _ hu,hy']
    exact hz'.trans_le (sub_le_self _ (mul_nonneg (le_max_right ..) hk))
  rw [max_eq_left (show 0 ≤ z.re+2*R by linarith only [hu,hR])] at hz'
  rcases le_total z.re 0 with hu'|hu'
  · refine hz'.trans_le (le_trans ?_ (h.lower _ ht _ hu'))
    linarith only [hy.2,hRk,mul_le_mul_of_nonneg_right hu hk]
  rw [h.slope t ht _ hu']
  linarith only [hz',hy.2,hRk,mul_nonneg hR.le hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
