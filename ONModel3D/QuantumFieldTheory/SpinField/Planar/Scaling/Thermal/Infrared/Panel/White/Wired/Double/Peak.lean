module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Peak
import Mathlib.Tactic.Linarith

/-! Root the second harmonic at a dyadic susceptibility peak in the
current row. All radii used by the charge comparison stay below the
moving terminal radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Qualification (amplitude)
open Thermal.Length Thermal.Length.Weak
open Equator.Window.Ramp.Budget.Trial.Wired.Double
open Critical (mem_box_norm)
open Stress.Fixed.Construction.WallGate (exteriorPin)
open Thermal.Length.Weak.Exterior (arm arm_pos)
open Thermal.Ring (patches)

variable {α C : ℝ} {s d : ℕ}

theorem ratio_sq (β : Length.Band) (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hd : s ≤ d) :
    amplitude (XY.freeState β) s / amplitude (XY.freeState β) d ≤ C * ((d:ℝ) / s) ^ 2 := by
  have hp := h.pos
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hx : (1:ℝ) ≤ d / (s:ℝ) := (one_le_div hs').mpr (Nat.cast_le.mpr hd)
  have he : ((d:ℝ) / s) ^ ((3:ℝ)/2 - α) ≤ ((d:ℝ) / s) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  exact (h.harmonic s d hs hd le_rfl).trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans h.constant))

theorem regular (β : Length.Band) (h : Power.Row (XY.freeState β) α C d) :
    Charge.Regular (amplitude (XY.freeState β)) (-2) C d := by
  intro s hs hd
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (hs.trans hd)
  rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,inv_div]
  exact (div_le_iff₀ (h.free.amplitude_pos d)).mp (ratio_sq β h hs hd)

theorem comparable (β : Length.Band) (h : Power.Row (XY.freeState β) α C d) (hs : 1 ≤ s) (hd : s ≤ d)
    {A : ℝ} (ha : (d:ℝ) / s ≤ A) : amplitude (XY.freeState β) s ≤ C * A^2 * amplitude (XY.freeState β) d := by
  apply (div_le_iff₀ (h.free.amplitude_pos d)).mp
  exact (ratio_sq β h hs hd).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ha _) (zero_le_one.trans h.constant))

private theorem floor :
    ∃ c : ℝ, 0 < c ∧ ∀ (β : Length.Band) (i : ℕ), Peak β i → ∀ v ∈ box (3*2^i),
      ∀ᶠ M : ℕ in atTop, ∀ x y : ↥(box M), x.val = 0 → y.val = v →
        c * Weak.level β (2^i)^2 ≤
          response (freeGraph (in_band β.property).1.le (box M)) 1 x y := by
  obtain ⟨d,hd,hh⟩ := Weak.Peak.enlarged 3
  refine ⟨d/2,half_pos hd,fun β i hp v hv => ?_⟩
  have hb := in_band β.property
  have hlt : d/2 * Weak.level β (2^i)^2 < spinTwoPoint (XY.freeState β) (v-0) := by
    rw [sub_zero]
    refine (mul_lt_mul_of_pos_right (half_lt_self hd)
      (pow_pos (level_pos hb (one_le_pow₀ one_le_two)) 2)).trans_le ?_
    rw [level_sq hb]
    exact hh β i hp v hv
  filter_upwards [(tendsto_freeResponse (in_band β.property).1.le eventually_subset_box 0 v).eventually_const_lt hlt] with M hM
  intro x y hx hy
  rw [← hx,← hy,freeResponse,dite_eq_left ⟨x.property,y.property⟩] at hM
  exact hM.le

theorem peak (hC : 1 ≤ C) (ht : Current.BoundedTwist) :
    ∃ K : ℕ, 32 ≤ K ∧ ∃ B > (0:ℝ), ∀ (β : Length.Band) (j : ℕ), Peak β (j+1) →
      Power.Row (XY.freeState β) α C (2^(j+1)) →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (x : ↥(box N)),
      (∀ y ∈ S, (↑(K*(8*2^(j+1)):ℕ):ℝ) ≤ ‖y.val - x.val‖) →
      diagonal (freeGraph (in_band β.property).1.le (box N)) S x ≤ B * amplitude (XY.freeState β) (2^(j+1)) := by
  obtain ⟨P,hP,hp⟩ := exteriorPin ht
  obtain ⟨L,hL,ha⟩ := Thermal.Length.Remote.absorb (by positivity : 0 ≤ 8*arm P^2)
  obtain ⟨D,hD,he⟩ := Exterior.echo_price (le_refl 2) (by norm_num) hC hP
  obtain ⟨c,hc,hf⟩ := floor
  let K := max 32 L
  have hK : 32 ≤ K := le_max_left ..
  have h₀ : 0 < patches K := by unfold patches; positivity
  have h₁ := arm_pos hP.le
  refine ⟨K,hK,4*patches K*D*arm P/c,by positivity,?_⟩
  intro β j hj h N S x hs
  let s := 2^(j+1)
  have hs' : 1 ≤ s := one_le_pow₀ one_le_two
  have hβ := in_band β.property
  obtain ⟨v,hv,hfar⟩ := point j
  have hz : (0:Site) ∈ box (3*s) := mem_box_norm.mpr (by simp)
  have hd := ha β β.property (j+1) hj 0 hz v hv
  rw [sub_zero] at hd
  have hb : 0 < amplitude (XY.freeState β) s := h.free.amplitude_pos _
  have hreg := regular β h
  have hsignal := he β (j+1) j le_rfl hj hreg v
    (Critical.Cut.box_subset (by omega : 3*s ≤ 6*s) hv) hfar
  obtain ⟨M,hM,hN,hy,hw⟩ := ((eventually_ge_atTop (K*(8*s))).and
    ((eventually_ge_atTop (2*N)).and
      ((Exterior.eventual_floor (β := β) hP.le hL hs' hd).and
        (hf β (j+1) hj v hv)))).exists
  have hsub : box (3*s) ⊆ box M := by
    have := Nat.mul_le_mul_right (8*s) hK
    exact Critical.Cut.box_subset (by omega)
  let o : ↥(box M) := ⟨0,hsub hz⟩
  let y : ↥(box M) := ⟨v,hsub hv⟩
  have hsmall : box (3*s) ⊆ box (2*(8*s)) := Critical.Cut.box_subset (by omega)
  have hr : 1 ≤ 8*s := by omega
  refine (transfer (in_band β.property).1.le hK hr hM hN S x hs o rfl).trans ?_
  refine shell hp hP.le hβ hK hL (le_max_right _ _) hs' hM hD hb hc o y
    (hsmall hz) (hsmall hv) ?_ (hy o y rfl rfl) (hw o y rfl rfl)
  exact hsignal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double
end
