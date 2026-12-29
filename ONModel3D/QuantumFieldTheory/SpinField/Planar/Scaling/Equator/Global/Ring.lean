module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Nine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Short
import Mathlib.Tactic.Linarith

/-! # Uniform rectangular increments in the free plane

A short extension is partitioned across its width. For a long
extension the added region doubles at each cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open Filter MeasureTheory Set
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The condition outside the grid can be chosen freely. Inside the
grid only its colour mask up to null sets is relevant. -/
theorem Nine.apply {S : Finset Sweep.Site → ℝ} {M κ K w h : ℝ}
    {A J Y : Set ℂ} {p : ℂ → ℂ} {b : ℤ → ℤ → Prop}
    (h9 : Nine S κ K) (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hw : 0 < w) (hh : 0 < h) (hwh : w ≤ κ*h) (hhw : h ≤ κ*w) (hb : ¬ b 0 0)
    (hp : Front.Rigid p) (ha : Sweep.Window A) (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (hfar : ∀ z ∈ Grid.center (3*w) (3*h), p z ∉ Y)
    (hx : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Grid.center w h ↔ p z ∈ A)
    (hc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Grid.center (3*w) (3*h) →
      (z ∈ Grid.cells w h b ↔ p z ∈ J)) :
    Arm.Slot.charge S A J Y ≤ K := by
  refine le_trans (Short.local_price hs he hp ha hj hy (Grid.window_center ..)
    (Grid.window_center ..) (Grid.window_cells ..) ?_ ?_ (Grid.disjoint_center w h hb)
    hfar hx hc) (h9 w h hw hh hwh hhw b hb)
  · intro z hz
    exact ⟨by linarith only [hz.1,hw],by linarith only [hz.2,hh]⟩
  · exact fun _ hz => ⟨hz.1,hz.2.1⟩

/-- The whole extension may be arbitrarily long once the central
rectangle is at least as long as its width. -/
theorem long (hν : IsFreeBoundaryState betaChi ν) : Long (Plane.entropy ν) :=
  long_of_slit (Plane.strip hν) (fun hq hu => Rim.slit hν hq hu)
    (Rim.bound hν le_rfl (by norm_num) (show (0:ℝ) < 1 by norm_num))

/-- Every added piece of a short extension uses the same central-cell
estimate, including the first and last pieces of the row. -/
theorem short (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m w l : ℝ, 0 < m → m ≤ w → m ≤ l →
      stripCost (Plane.entropy ν) w (l+m) - stripCost (Plane.entropy ν) w l -
        m*stripRate (Plane.entropy ν) w ∈ Icc 0 (C*w/m) := by
  obtain ⟨K,hK,h9⟩ := nine hν (show (1:ℝ) ≤ 2 by norm_num)
  exact ⟨2*K,mul_nonneg zero_le_two hK,fun _ _ _ hm hw hl =>
    Short.bound (Plane.strip hν) (Plane.box hν).exterior hK h9 hm hw hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
