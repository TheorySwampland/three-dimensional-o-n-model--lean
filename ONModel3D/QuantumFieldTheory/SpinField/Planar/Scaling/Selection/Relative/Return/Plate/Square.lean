module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second moment of the dwell time on a plate, before merging
the two independent labels. Both endpoints may be weakened. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open NonGaussian NonGaussian.Bridge
open Current.Twist.Row Current.Twist.Row.Label Current.Twist.Row.Label.Moment
open Thermal.Length Thermal.Length.Arrival
open Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude)

local notation "ν₀" => XY.freeState betaChi
local notation "ρ₀" => ((3:ℝ)/2)

theorem square :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ K > (0:ℝ), ∀ t : ℕ, 1 ≤ t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ x y : ↥(box N),
        let G := freeGraph betaChi_pos.le (box N)
        let P := place N w
        let D := plate t z
        let b := amplitude ν₀ t
        second G q D P x y ≤ K * D.card * b *
          (diagonal G q D P x y + b / ((D.card:ℝ) * Weak.level betaChi t ^ 2) *
            pairs G q D P x y) := by
  obtain ⟨F,hF,hf⟩ := Point.harmonic free_at_chi
  obtain ⟨R,hR,hrow⟩ := row free_at_chi
  have hρ : 0 ≤ ρ₀ := by norm_num
  have hρ' : ρ₀ < 3 := by norm_num
  obtain ⟨m,ho,hm,h₁,h₂⟩ := choose_order (by norm_num : ρ₀ + 1 < 3)
  obtain ⟨k,hk,Z,hZ,E,_,hfactory⟩ := free_factory hρ hρ' m
  obtain ⟨p⟩ := subdivision m hk
  obtain ⟨c,hc,hint⟩ := Diagonal.inner hρ hρ' hF
  obtain ⟨H,hH,hfloor⟩ := uniform_floor ρ₀ hF
  obtain ⟨a,ha⟩ := prices p ρ₀ F Z E R hc
  let K := max 1 (max a.paymentFactor (bottomCost p H))
  have hK : 1 ≤ K := le_max_left ..
  have hk' : a.paymentFactor ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk'' : bottomCost p H ≤ K := (le_max_right ..).trans (le_max_right ..)
  let U := max (Moment.price (2*K)) (H*H^(m-1))
  have hp : 0 < U := lt_of_lt_of_le (by positivity : 0 < H * H^(m-1)) (le_max_right ..)
  obtain ⟨d,hd,hdrop⟩ := Ratio.Window.drop (by norm_num : (0:ℝ) < 24)
  have hL : 12 ≤ d*18 := by omega
  refine ⟨d*18,hL,U,hp,?_⟩
  intro t ht N w z q hq x y G P D b
  have hν := Active.band Label.critical
  have hb : 0 < b := hν.amplitude_pos t
  have hg : 0 < Weak.level betaChi t ^ 2 :=
    sq_pos_of_pos (Weak.level_pos (in_band Label.critical.property) ht)
  have hD : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (plate_nonempty _ _))
  have hdiag : 0 ≤ diagonal G q D P x y := Finset.sum_nonneg fun _ _ => four_nonneg ..
  have hpairs : 0 ≤ pairs G q D P x y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..
  have hl := hfloor Label.critical t ht (hf t)
  have hrad := radius ht (plate_size ht z).1 hl h₂
  by_cases hM : 1 ≤ D.card*b
  · obtain ⟨n,hstart,hs⟩ := p.root t
    have hcost := bottom_cost p ht hD.le hb hs hrad hk''
    have hmul := hdrop hν (18*t) (by omega)
    rw [← Nat.mul_assoc] at hmul
    have hbulk := Production.free_bulk (β := Label.critical) (m := m) hL hmul hq
    have htest := hfactory Label.critical _ hbulk
    have hrow' (u) (hu : u ∈ D) : (∑ v ∈ D, twoPoint ν₀ (u-v)) ≤
        R * D.card * Weak.level Label.critical t ^ 2 := by
      rw [← level_density]
      exact hrow t ht z u hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show Moment.price (2*K) ≤ U from le_max_left ..) hD.le)
        hb.le) (add_nonneg hdiag (mul_nonneg (div_nonneg hb.le (mul_nonneg hD.le hg.le)) hpairs)))
    apply second_of_screens (G := G) (P := P) x y hq.nonneg hq.upper (plate_nonempty t z)
      hb hg hM p.radix_pos
      p.half_pos hm ho hK p.radix_large
      ((plate_subset _ _).trans (p.window z hstart)) hcost
    intro i hi o
    exact Sheet.admissible (β := Label.critical) (z := z) (G := G) (P := P)
      (p.layer ht hstart hs hi) a (zero_le_one.trans hR) ha hm hrow'
      hρ hF hZ hc h₁ hk' (hf t) (hint Label.critical t ht (hf t)) htest o
  have hs : 1 ≤ U * b :=
    (little hH ht hb hD.le hρ' hl hrad (not_le.mp hM).le).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hb.le)
  refine (small_second x y hq.nonneg hq.upper D P).trans ?_
  have h₃ : (D.card:ℝ) ≤ U*D.card*b :=
    (le_mul_of_one_le_left hD.le hs).trans_eq (by ring)
  exact mul_le_mul h₃ ((half_le_self hdiag).trans
    (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
