module

public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Weak
public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Result

/-! The two oriented layers converge jointly at the lower endpoint
of the common field window, along all even widths. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

variable {N : ℕ+} {β ρ A δ a : ℝ} {M r R : ℕ} [NeZero M]

theorem tilted (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hA : 0 < A)
    (hrel : ρ * A = spontaneousMagnetization N β ^ 2)
    (hd : 0 < δ) (hu : δ < 1/32) (ha : δ < a/16)
    (hp : Shape.Power N β ρ (spontaneousMagnetization N β) M δ a)
    (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2*M) :
    Gauge.Tilted N β ρ (spontaneousMagnetization N β) A r R M (Excess.lower δ) :=
  of_weak hN hβ hρ hm hd (hu.trans (by norm_num)) hr hR
    (Temporal.weak hN hβ hρ hm hA hrel hd hu ha hp hr hR hM)

theorem of_peaks (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ)
    (hm : 0 < spontaneousMagnetization N β) (hA : 0 < A)
    (hrel : ρ * A = spontaneousMagnetization N β ^ 2)
    (hd : 0 < δ) (hu : δ < 1/32)
    (hp : Shape.Peaks N β ρ (spontaneousMagnetization N β) M δ)
    (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2*M) :
    Gauge.Tilted N β ρ (spontaneousMagnetization N β) A r R M (Excess.lower δ) :=
  tilted (a := 1/2) hN hβ hρ hm hA hrel hd hu (hu.trans_eq (by norm_num))
    (Shape.power_half.mpr hp) hr hR hM

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
