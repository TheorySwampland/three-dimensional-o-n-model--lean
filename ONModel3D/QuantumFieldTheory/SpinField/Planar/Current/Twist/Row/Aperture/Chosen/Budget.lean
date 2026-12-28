module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Chart

/-! Averaging the starts of a bridge against the geometric endpoint window.
The ratio of the panel scale to the observation scale enters only through
a fixed constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N j v : ℕ} {p A : ℝ} {d : ℕ}

def boost (d : ℕ) := ((2:ℝ)^d)^3

def cap (A : ℝ) (d : ℕ) := A * boost (d+5)

theorem boost_pos (d : ℕ) : 0 < boost d := by unfold boost; positivity

theorem cap_pos (hr : ∀ v, Adaptive.Record ν p A v) (d : ℕ) : 0 < cap A d :=
  mul_pos (zero_lt_one.trans_le (hr 0).one) (boost_pos _)

theorem clock_le (hν : IsFreeBoundaryState betaChi ν) (j d : ℕ) :
    Contact.clock ν (j+d) ≤ boost d * Contact.clock ν j := by
  have hm := Qualification.amplitude_antitone hν
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right j d))
  unfold Contact.clock boost
  exact (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ ((2:ℝ)^(j+d))^3)).trans_eq
    (by rw [pow_add]; ring)

private theorem row_bound (hν : IsFreeBoundaryState betaChi ν)
    (hr : ∀ v, Adaptive.Record ν p A v) (j d : ℕ) :
    boxSum ν (2^(j+d+5)) ≤ ((box (2^j)).card : ℝ) * axial ν (2^j) * cap A d := by
  have hd := (hr (j+d+5)).density (j+d+5) 0 rfl
  simp only [boxDensity,pow_zero,one_pow,mul_one,Nat.cast_pow,Nat.cast_two] at hd
  have hb := (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^(j+d+5))^3)).mp hd
  have hg : axial ν (2^(j+d+5)) ≤ axial ν (2^j) :=
    axial_antitone hν (Nat.pow_le_pow_right (by decide) (by omega))
  have hA : 0 < A := zero_lt_one.trans_le (hr 0).one
  have hc : ((2:ℝ)^j)^3 ≤ (box (2^j)).card := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    exact_mod_cast Nat.pow_le_pow_left (show 2^j ≤ 2*2^j+1 by omega) 3
  have ha := (axial_pos hν (2^j)).le
  refine hb.trans ?_
  calc
    _ ≤ A * axial ν (2^j) * ((2:ℝ)^(j+d+5))^3 := by gcongr
    _ = ((2:ℝ)^j)^3 * axial ν (2^j) * cap A d := by
      unfold cap boost
      rw [add_assoc,pow_add 2 j]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha) (cap_pos hr _).le

theorem budget (hν : IsFreeBoundaryState betaChi ν) (hr : ∀ v, Adaptive.Record ν p A v)
    (j d : ℕ) (a : ↥(box N)) :
    ENNReal.ofReal (Contact.unit ν j) * inflow (chart a) (j+d) (ends j) ≤
      ENNReal.ofReal (cap A d) := by
  let D := Finset.univ.filter fun x : ↥(box N) => x.val ∈ box (2^j)
  let F := fun x : ↥(box N) =>
    ENNReal.ofReal (∑ y ∈ (chart a).panel (j+d), response (graph N) 1 x y)
  have he : inflow (chart a) (j+d) (ends j) = ∑ x ∈ D, F x := by
    unfold D
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ends weight
    split
    · rw [one_mul]; rfl
    · rw [zero_mul]
  have H : (∑ x ∈ D, F x) ≤ ∑ _x ∈ box (2^j), ENNReal.ofReal
      (((box (2^j)).card : ℝ) * axial ν (2^j) * cap A d) := by
    refine Finset.sum_le_sum_of_injOn Subtype.val (fun _ _ _ _ h => Subtype.ext h)
      ?_ ?_ (fun _ _ _ => zero_le)
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      refine ENNReal.ofReal_le_ofReal ((sum_response_le hν le_rfl x ?_).trans (row_bound hν hr j d))
      intro y hy
      have hy' : y.val ∈ Prediction.region 0 (16*2^(j+d)) :=
        Relative.Probe.frame_outside _ _ (Finset.mem_filter.mp hy).2
      rw [Prediction.mem_region,sub_zero] at hy'
      have hx' : x.val ∈ box (2^(j+d)) :=
        box_in (Nat.pow_le_pow_right (by decide) (by omega)) (Finset.mem_filter.mp hx).2
      rw [Critical.mem_box_norm] at hx' hy' ⊢
      refine (norm_sub_le _ _).trans ((add_le_add hy' hx').trans ?_)
      exact_mod_cast (show 16*2^(j+d)+2^(j+d) ≤ (2:ℕ)^(j+d+5) by
        rw [pow_add 2 (j+d)]
        norm_num
        omega)
  rw [he]
  refine (mul_le_mul_right H _).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Contact.unit_pos hν _).le]
  have hc : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have hg := axial_pos hν (2^j)
  congr 1
  rw [Contact.unit,Contact.window,Finset.card_product,Nat.cast_mul]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
