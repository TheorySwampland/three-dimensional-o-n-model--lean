module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Size

/-! Enlarge the scale by two more dyadic steps so that the cutoff is
one on the first-mark window. Its square has a bounded normalized mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

open Bridge.Chain.Marks (lag measurable_lag)

variable {ν : Law} {N j v : ℕ} {p A : ℝ}

def extra (V : Annulus) := depth V + 2

theorem tile_le (hν : IsFreeBoundaryState betaChi ν) (V : Annulus) (j : ℕ)
    (a : ↥(box N)) :
    let v := j+extra V
    let φ : ↥(box N) → ℝ≥0∞ := (medium hν v (chart a) (fun _ => zero_le_one)).mark (cut 2 4)
    ∀ s, lag (tile V j N) 1 s ≤
      ENNReal.ofReal (boost (extra V) * Contact.clock ν j) * lag φ 1 s := by
  intro v φ s
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (clock_le hν j (extra V))) _)
  rw [lag,lag,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_left
  rw [tile,weight]
  split
  · rename_i hx
    have h : ‖State.place v 0 x.val‖ ≤ 2 := State.Arrival.place_le (by
      rw [sub_zero]
      change x.val ∈ box (2^(j+(depth V+2)))
      rwa [← add_assoc,pow_add 2 (j+depth V),mul_comm _ (2^2),show (2:ℕ)^2 = 4 by decide])
    change 1 ≤ ENNReal.ofReal (Contact.clock ν v) *
      ENNReal.ofReal (cut 2 4 (State.place v 0 x.val) / Contact.clock ν v)
    rw [cut_one (by norm_num : (2:ℝ) < 4) h,← ENNReal.ofReal_mul (Contact.clock_pos hν v).le,
      mul_div_cancel₀ _ (Contact.clock_pos hν _).ne',ENNReal.ofReal_one]
  exact zero_le

theorem tile_square (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hr : ∀ v, Adaptive.Record ν p A v) (V : Annulus) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ Y : Reading ↥(box N), Measurable Y ∧
        (∀ s, lag (tile V j N) 1 s ≤ ENNReal.ofReal
          (boost (extra V) * Contact.clock ν j) * Y s) ∧
        whole ν j N (fun s => Y s * Y s) ≤ ENNReal.ofReal C := by
  obtain ⟨K,hK,h⟩ := tide_lag (p := p) (A := A) hν hp hp' (le_rfl : 16 ≤ (16:ℕ))
    (by norm_num : (4:ℝ) < 16) (zero_le_one.trans (hr 0).one) Windows.nil
    (cut_window (by norm_num : (2:ℝ) < 4))
  let d := extra V
  have hc := cap_pos hr d
  refine ⟨K*cap A d+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with j hj
  have hv : 3 ≤ j+d := hj.trans (Nat.le_add_right _ _)
  filter_upwards [fit hν (hr (j+d)) hv] with N hN
  obtain ⟨o,ho⟩ := hN
  let φ : ↥(box N) → ℝ≥0∞ :=
    (medium hν (j+d) (chart o) ho.ready.intact.nonneg).mark (cut 2 4)
  let Y := lag φ 1
  have hm : Measurable Y := measurable_lag _ _
  refine ⟨Y,hm,tile_le hν V j o,?_⟩
  have hy : Measurable fun s => Y s * Y s := hm.mul hm
  have hq : (0 : ↥(box N) → ℝ) ≤ 1 := zero_le_one
  have hh := Calm.final_end (graph N) (σ := ends j) (L := []) hq hy
    (end_panel o (Nat.le_add_right j d))
  rw [ENNReal.ofReal_one,one_mul] at hh
  refine (mul_le_mul_right (hh.trans (h (chart o) (j+d) ho.ready ho.pristine ho.record
    (ends j))) _).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_right (budget hν hr j d o) _).trans ?_
  rw [← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
