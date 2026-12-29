module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Actual.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original rectangle and band, including variants in which
only part of the middle band is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open StatisticalMechanics
open NonGaussian (betaChi)

namespace Actual

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K α : ℝ}
    {S : Finset Sweep.Site → ℝ}

/-- The thickness and the constant are uniform over all scales
and all Borel graphs satisfying the two shoulder conditions. -/
def Bound (S : Finset Sweep.Site → ℝ) (K α : ℝ) : Prop :=
  ∃ h₀ C : ℝ, h₀ ∈ Ioc (0:ℝ) 1 ∧ 0 ≤ C ∧
    ∀ {R h : ℝ} {g : ℝ → ℝ}, 0 < R → h ∈ Ioc (0:ℝ) h₀ → Data K R g →
      fee S (box 0 (2*R) (8*R)) (band R h g) (lower g) ≤ C*h^α

theorem of_estimate (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Estimate S .curved α) (hK : 0 ≤ K) : Bound S K α := by
  obtain ⟨p,C,hp,hC,hc⟩ := h (2*K) (1/32) (by positivity) ⟨by norm_num,le_rfl⟩
  refine ⟨min p 1,C,⟨lt_min hp zero_lt_one,min_le_right ..⟩,hC,?_⟩
  intro R h g hR hh d
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh.2
  exact (d.restrict hs he hR h₂).trans
    (hc ⟨hh.1,h₁⟩ (d.frame hK hR) d.cut (d.test hR hh.1))

theorem bound (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 ≤ K) (hα : 0 < α) (ha : α < 1) :
    Bound (Plane.entropy ν) K (α/32) :=
  of_estimate (Plane.strip hν).submod (Plane.box hν).exterior
    (Shoulder.bound hν hα ha) hK

/-- Read only part of the middle band. Its remaining points may have
already been put into the given region, while the far end is arbitrary
outside the rectangle. -/
theorem Bound.charge (h : Bound S K α) (hs : Submodular S) (he : ExteriorMonotone S) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ {R h : ℝ} {g : ℝ → ℝ} {X A Y : Set ℂ},
      0 < R → h ∈ Ioc (0:ℝ) h₀ → Data K R g →
      Sweep.Window X → Sweep.Window A → Sweep.Window Y →
      X ⊆ band R h g → Disjoint A X → Disjoint (box 0 (2*R) (8*R)) Y →
      (∀ z ∈ box 0 (2*R) (8*R), z ∉ band R h g → (z ∈ A ↔ z.im < g z.re)) →
      Arm.Slot.charge S X A Y ≤ C*h^α := by
  obtain ⟨h₀,C,hp,hC,h⟩ := h
  refine ⟨h₀,C,hp.1,hC,?_⟩
  intro R a g X A Y hR hh d hx ha hy hi hd ho hb
  let P := box 0 (2*R) (8*R)
  have hsub : band R a g ⊆ P :=
    (d.subset hR (hh.2.trans hp.2)).trans fun _ hz =>
      ⟨hz.1.trans_le (by linarith only [hR]),hz.2.trans_le (by linarith only [hR])⟩
  let B := P ∩ lower g
  have hbe : B = P ∩ lower (profile R g) := by
    ext z
    refine and_congr_right_iff.mpr fun hz => ?_
    have hg : |z.re| < 2*R := by simpa only [Complex.zero_re,sub_zero] using hz.1
    change z.im < g z.re ↔ z.im < profile R g z.re
    rw [same hg]

  have hm : MeasurableSet B := by
    rw [hbe]
    exact (window_box ..).measurable.inter d.cut.measurable
  have hfee : fee S P (band R a g) B = fee S P (band R a g) (lower g) := by
    have hu : P \ B = P \ lower g := by unfold B; grind
    have hl : P ∩ B = P ∩ lower g := by unfold B; grind
    rw [fee,hl,hu,fee]
  refine (local_charge hs he (window_box ..) hx ha.measurable ha hy hd
    (ho.mono_left (hi.trans hsub)) ho (fun _ _ _ => Iff.rfl)).trans ?_
  refine (localize hs he (window_box ..) (window_box ..) hx (d.window hR a)
    ha.measurable hm Subset.rfl hi hsub ?_).trans (hfee.trans_le (h hR hh d))
  intro z hz hn
  exact (and_iff_right hz).trans (hb z hz hn).symm

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
