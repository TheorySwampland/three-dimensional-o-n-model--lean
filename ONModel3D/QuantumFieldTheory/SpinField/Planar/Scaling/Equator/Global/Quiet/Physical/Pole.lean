module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Frontier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Pole
public import UniqueCFT.Entropy.Curve.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rotated pole windows at orbit radius one and the exact
decomposition of the lattice pole into two mutual informations and
the conditional information between the two long windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop (Gap actual long₁ long₂)
open UniqueCFT.Geometry

def outer (κ : ℝ) : Set ℂ := Price.Pole.frame ⁻¹' long₂ 1 (thickness κ)

def inner (κ : ℝ) : Set ℂ := Price.Pole.frame ⁻¹' long₁ 1 (thickness κ)

theorem outer_nested : Nested outer :=
  (arc_nested (8*angleWidth) (20*angleWidth)).rotate (Circle.exp (-(π/4)))

theorem inner_nested : Nested inner :=
  (arc_nested 0 (12*angleWidth)).rotate (Circle.exp (-(π/4)))

variable {S : Finset Sweep.Site → ℝ} {κ r b : ℝ}

private theorem pole_unit (hκ : 1 < κ) :
    0 < thickness κ ∧ (κ+1)*thickness κ = 1 := by
  have hp : 0 < κ+1 := add_pos (zero_lt_one.trans hκ) zero_lt_one
  exact ⟨one_div_pos.mpr hp,by rw [thickness, mul_one_div, div_self hp.ne']⟩

theorem pole_shape (hs : TranslationInvariant S) (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Price.Shape (κ*thickness κ) (thickness κ) (1/8) True
      (outer κ \ inner κ) (outer κ ∩ inner κ) (inner κ \ outer κ) := by
  obtain ⟨hr,hunit⟩ := pole_unit hκ.1
  have hR := le_mul_of_one_le_left hr.le hκ.1.le
  have hU := mul_le_mul_of_nonneg_right hκ.2.le hr.le
  have hsum : κ*thickness κ + thickness κ = 1 := by linarith only [hunit]
  have g := Price.Pole.shape hs hr hR hU
  simp only [hsum, preimage_sdiff, preimage_inter] at g
  rw [inter_comm] at g
  exact g

theorem pole_facing (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Facing (outer κ) (inner κ) ∧ Facing (inner κ) (outer κ) := by
  obtain ⟨hr,hunit⟩ := pole_unit hκ.1
  have hR := le_mul_of_one_le_left hr.le hκ.1.le
  have hg : Gap 1 (thickness κ) := ⟨hr,by linarith only [hr,hunit,hR]⟩
  exact ⟨(facing hg (8*angleWidth) (20*angleWidth) 0 (12*angleWidth)).rotate
      (Circle.exp (-(π/4))),
    (facing hg 0 (12*angleWidth) (8*angleWidth) (20*angleWidth)).rotate
      (Circle.exp (-(π/4)))⟩

private theorem frame_scale {L : ℝ} (hL : 0 < L) (A : Set ℂ) :
    magnify L (Price.Pole.frame ⁻¹' A) = Price.Pole.frame ⁻¹' magnify L A := by
  have hmap (t : ℝ) (z : ℂ) : Price.Pole.frame (t • z) = t • Price.Pole.frame z :=
    (rotation (Circle.exp (-(π/4)))).map_smul t z
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Price.Pole.frame x,hx,(hmap L x).symm⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨L⁻¹ • z, ?_, smul_inv_smul₀ hL.ne' z⟩
    change Price.Pole.frame (L⁻¹ • z) ∈ A
    rw [hmap, ← he, inv_smul_smul₀ hL.ne']
    exact hx

theorem pole_eq (hs : StripEntropy S b) (hκ : κ ∈ Ioo (1:ℝ) 2) (hr : 0 < r) :
    Loop.Ratio.pole S (κ*r) r =
      mutualCost S (loopQuarter (κ*r) r 1) (loopQuarter (κ*r) r (-1)) +
        exteriorCost S (ball 0 (κ*r)) (ball 0 (κ*r+2*r)) -
        Curve.reading S ((κ+1)*r) (outer κ ∩ inner κ) (outer κ \ inner κ) (inner κ \ outer κ) := by
  let R := κ*r
  let L := (κ+1)*r
  have hR : r ≤ R := le_mul_of_one_le_left hr.le hκ.1.le
  have hg : Gap (R+r) r := ⟨hr,by linarith only [hr,hR]⟩
  have hL : 0 < L := mul_pos (add_pos (zero_lt_one.trans hκ.1) zero_lt_one) hr
  have hL₀ : L = R+r := by dsimp only [L,R]; ring
  have hL₁ : L*thickness κ = r := calc
    L*thickness κ = (κ+1)*thickness κ*r := by dsimp only [L]; ring
    _ = r := by rw [(pole_unit hκ.1).2, one_mul]
  have h₁ : magnify L (inner κ) = Price.Pole.frame ⁻¹' long₁ (R+r) r := by
    rw [inner, frame_scale hL, long₁, arc_scale hL, mul_one, hL₁, hL₀]
    rfl
  have h₂ : magnify L (outer κ) = Price.Pole.frame ⁻¹' long₂ (R+r) r := by
    rw [outer, frame_scale hL, long₂, arc_scale hL, mul_one, hL₁, hL₀]
    rfl
  have hmeet : magnify L (outer κ ∩ inner κ) = magnify L (outer κ) ∩ magnify L (inner κ) :=
    image_inter (smul_right_injective ℂ hL.ne')
  have hw₁ : Sweep.Window (long₁ (R+r) r) := ArcLoop.window ..
  have hw₂ : Sweep.Window (long₂ (R+r) r) := ArcLoop.window ..
  have hi := inner_nested.window hκ
  have ho := outer_nested.window hκ
  have hc : conditional (actual S hg).S ((actual S hg).U ∪ (actual S hg).V)
      (actual S hg).gap₁ (actual S hg).gap₂ =
      Curve.reading S L (outer κ ∩ inner κ) (outer κ \ inner κ) (inner κ \ outer κ) := calc
    _ = Arm.Slot.charge S (long₂ (R+r) r \ long₁ (R+r) r)
        (long₁ (R+r) r ∩ long₂ (R+r) r) (long₁ (R+r) r \ long₂ (R+r) r) := by
      change conditional (planeReading S) (loopQuarter R r 1 ∪ loopQuarter R r (-1)) _ _ = _
      rw [hg.base, Arm.Slot.charge_symm]
      exact Loop.Lattice.info_eq S (hw₁.inter hw₂) (hw₁.sdiff hw₂) (hw₂.sdiff hw₁)
    _ = _ := by
      rw [read_eq S hL (ho.inter hi) (ho.sdiff hi) (hi.sdiff ho), scale_diff hL, scale_diff hL,
        hmeet, h₁, h₂, ← preimage_sdiff, ← preimage_sdiff, ← preimage_inter,
        inter_comm (long₂ (R+r) r) (long₁ (R+r) r)]
      exact Contact.rotated (Price.Pole.pull hs.translate) (hw₂.sdiff hw₁) (hw₁.inter hw₂) (hw₁.sdiff hw₂)
  rw [Loop.Ratio.pole_eq hs.site hg, LoopEntropy.contact, hc]
  change mutualInfo (planeReading S) (loopQuarter R r 1) (loopQuarter R r (-1)) +
    mutualInfo (planeReading S) (closedBall 0 R) (ball 0 (R+2*r))ᶜ - _ = _
  have hu := window_loopQuarter R r 1
  have hv := window_loopQuarter R r (-1)
  rw [planeReading_ring hs.site (hr.trans_le hR) hr,
    mutualInfo, planeReading_eq hu, planeReading_eq hv, planeReading_eq (hu.union hv), mutualCost]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
