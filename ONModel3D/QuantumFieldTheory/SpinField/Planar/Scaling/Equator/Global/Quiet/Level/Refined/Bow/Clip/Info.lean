module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Low
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After clipping, the two entropy charges can be compared
separately. The vacuum estimate does not need distant contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Filter Set Real MeasureTheory
open Latitude (widths belt)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ}
    {C β w l A B : ℝ} {g : Family} {X Y : Region}

def charge (G : Ground H) (x : H) (X Y : Region) (z : ℝ × ℝ) :=
  (Slice.arm (Table.net G z) x (X z) (Y z)).toReal

def Upper (B : ℝ) (f : Bow.Field) :=
  ∀ θ ∈ belt, ∃ u : ℝ → ℝ, IntegrableOn u widths ∧
    (∫ r in widths, u r) ≤ B ∧ ∀ᵐ r : ℝ ∂volume.restrict widths, f (θ,r) ≤ u r

def residual (F : Readout) (w : ℝ) (g : Family) (X Y : Region) :=
  expense F (last w g X) (last w g Y)

theorem All.clip_low (h : All C β w l g X Y) (hn : Labels t w g X Y)
    (N : Edge.Network G) (hp : Edge.Paid G 50000 w) (hs : Slice.Separated G x t) :
    Low (w^((5:ℝ)/4)) (residual (Slice.entropy G x t) w g X Y) := by
  intro θ ht
  have e := h θ ht
  have hw := e.tiny.1
  have hh := Edge.lower N hp hs ht (swell e.sweep e.active.2)
    (h.ready hn ht) hw (by positivity) (by linarith only [e.tiny.2])
  refine ⟨fun _ => w^((5:ℝ)/4),integrableOn_const measure_Ioo_lt_top.ne,?_,?_⟩
  · rw [widths,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem (show MeasurableSet widths from
    measurableSet_Ioo)] with r he hr
  rw [abs_of_nonpos (min_le_right ..),neg_le]
  exact le_min (he hr) (by exact neg_nonpos.mpr (by positivity))

theorem All.clip_bound (h : All C β w l g X Y) (hn : Labels t w g X Y)
    (N : Edge.Network G) (hp : Edge.Paid G 50000 w) (hs : Slice.Separated G x t)
    (ha : Upper B (charge G x (last w g X) (last w g Y))) :
    Bounds (w^((5:ℝ)/4)+B) (residual (Slice.entropy G x t) w g X Y) := by
  intro θ ht
  have e := h θ ht
  have hw := e.tiny.1
  have hh := Edge.four hs ht (swell e.sweep e.active.2)
    (h.ready hn ht) hw (by positivity) (by linarith only [e.tiny.2])
  obtain ⟨u,hu,hv,he⟩ := h.clip_low hn N hp hs θ ht
  obtain ⟨v,hv',hu',ha'⟩ := ha θ ht
  refine ⟨fun r => u r + v r,hu.add hv',?_,?_⟩
  · rw [integral_add hu hv']
    exact add_le_add hv hu'
  filter_upwards [he,ha',ae_restrict_of_ae hh,ae_restrict_mem
    (show MeasurableSet widths from measurableSet_Ioo)] with r hi hj hk hr
  have hk' : residual (Slice.entropy G x t) w g X Y (θ,r) ≤
      charge G x (last w g X) (last w g Y) (θ,r) :=
    (hk hr).eq.trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  have hm := (abs_le.mp hi).1.trans (min_le_left ..)
  have ho : 0 ≤ charge G x (last w g X) (last w g Y) (θ,r) := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith only [hm,hj,ho],by linarith only [hk',hj,(abs_nonneg _).trans hi]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
