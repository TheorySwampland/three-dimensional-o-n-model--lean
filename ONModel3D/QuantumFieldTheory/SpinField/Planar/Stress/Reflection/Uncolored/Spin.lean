module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import Mathlib.Tactic.FinCases

/-!
# The recorded open bonds in angular coordinates

A table of nonzero likelihood forces the two ends of each open edge
to have the same coordinate sign. Sign consistency therefore propagates
to any two sites in the same open component.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds mem_internal)
open NonGaussian Critical.AxialComparison
open NonGaussian.Residence (re_point)
open NonGaussian.Harmonic.Magnetic (im_point)

variable {A Ω : Finset Site} (o : ↥Ω) {s L : ℕ} {ω : BondState A} {q : Site → Site}

def coord (i : Fin 2) (z : Circle) : ℝ := if i = 0 then XY.re z else XY.im z

theorem coord_zero (z : Circle) : coord 0 z = XY.re z := rfl

theorem coord_one (z : Circle) : coord 1 z = XY.im z := rfl

theorem coord_point (σ : Spin 2) (i : Fin 2) : coord i (XY.point σ) = σ.val i := by
  fin_cases i
  · exact re_point _
  · exact im_point _

def spin (Ω : Finset Site) (a : ↥Ω → Circle) : SpinConfiguration 2 :=
  fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm a)

theorem coord_spin {x : Site} (hx : x ∈ Ω) (a : ↥Ω → Circle) (i : Fin 2) :
    (spin Ω a x).val i = coord i (a (WallGate.index o x)) := by
  rw [← coord_point, spin, fillRegion, dite_eq_left hx, WallGate.index, dite_eq_left hx]
  exact congrArg (coord i) (XY.point.apply_symm_apply _)

/-- The product of a single component across one lattice edge. -/
def value (a : ↥Ω → Circle) (i : Fin 2) (e : LatticeBond) : ℝ :=
  coord i (a (WallGate.index o e.1)) * coord i (a (WallGate.index o (target e)))

def probability (b : Bool) (u : ℝ) : ℝ :=
  if b then 1 - Real.exp (-(2 * betaChi * max u 0)) else Real.exp (-(2 * betaChi * max u 0))

theorem sample_kernel (ha : A ⊆ Ω) (ω : BondState A) (a : ↥Ω → Circle) :
    sample Ω (Arm.kernel ω) a =
      ∏ i, ∏ e, probability (ω i e) (value o a i e.val) := by
  change Arm.kernel ω (spin Ω a) = _
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  simp only [opening, coord_spin o (ha hx), coord_spin o (ha hy), probability, value,
    sub_sub_cancel]

theorem open_positive {a : ↥Ω → Circle} (ha : A ⊆ Ω)
    (hk : sample Ω (Arm.kernel ω) a ≠ 0) (i : Fin 2) (e : ↥(internalBonds A))
    (he : ω i e = true) : 0 < value o a i e.val := by
  rw [sample_kernel o ha] at hk
  have hv := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hk i
    (Finset.mem_univ _)) e (Finset.mem_univ _)
  by_contra hn
  exact hv (by simp [probability, he, max_eq_right (not_lt.mp hn)])

theorem matched {a : ↥Ω → Circle} (ha : A ⊆ Ω)
    (hk : sample Ω (Arm.kernel ω) a ≠ 0) {x y : Site} (hc : connected ω 1 x y) :
    adjustSign (XY.im (a (WallGate.index o x))) =
      adjustSign (XY.im (a (WallGate.index o y))) := by
  have he (e : ↥(internalBonds A)) (h : ω 1 e = true) :
      XY.im (a (WallGate.index o e.val.1)) < 0 ↔
        XY.im (a (WallGate.index o (target e.val))) < 0 := by
    have hv := open_positive o ha hk 1 e h
    rw [value, coord_one, coord_one] at hv
    rcases mul_pos_iff.mp hv with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hr.le)
    · exact iff_of_true hl hr
  have hs := Band.preserve (P := fun z => XY.im (a (WallGate.index o z)) < 0) he hc
  simp only [adjustSign, hs]

theorem Representatives.compatible (h : Representatives ω 1 s L q) (ha : A ⊆ Ω)
    {a : ↥Ω → Circle} (hk : sample Ω (Arm.kernel ω) a ≠ 0) :
    Compatible (region Ω (cubeWall L)) (lift o q) a := by
  intro i hi
  have hq := matched o ha hk (h.contact i.val (mem_region.mp hi))
  have he : WallGate.index o i.val = i := Subtype.ext (index_val o i.property)
  rw [he] at hq
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
