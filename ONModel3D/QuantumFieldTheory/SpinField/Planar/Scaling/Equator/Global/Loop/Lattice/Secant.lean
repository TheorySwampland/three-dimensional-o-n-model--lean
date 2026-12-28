module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Opening
public import UniqueCFT.Entropy.TubeConcavity

/-! Monotonicity at arbitrary integer meshes. Concavity uses only
the overlap of swept disks and strong subadditivity on their
common lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop


variable {S : Finset Sweep.Site → ℝ} {d R r M : ℝ} {n l : ℕ}

theorem concave (hs : StripEntropy S M) (h : Gap d r) :
    ConcaveOn ℝ (Icc 0 (π+π/2)) (entropy S d r) := by
  have hh (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ π+π/2) (hxy : x ≤ y) :
      entropy S d r x + entropy S d r y ≤ 2 * entropy S d r ((x+y)/2) := by
    have hw : 0 ≤ (y-x)/2 := div_nonneg (sub_nonneg.mpr hxy) zero_le_two
    have hc := charge_nonneg hs.submod d r ((y-x)/2) x ((y-x)/2)
    rw [charge_eq S h hw hx hw (by linarith only [hy]),
      show (y-x)/2 + x + (y-x)/2 = y by ring,
      show (y-x)/2 + x = (x+y)/2 by ring, show x+(y-x)/2 = (x+y)/2 by ring] at hc
    linarith only [hc]
  refine concaveOn_of_midpoint_nonneg (convex_Icc ..)
    (fun _ _ => average_nonneg hs.nonneg _) ?_
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact hh x y hx.1 hy.2 hxy
  rw [add_comm (entropy ..),add_comm x y]
  exact hh y x hy.1 hx.2 hxy

private theorem scaled (F : ℝ → ℝ) (hn : 0 < n) :
    16 * n * (F (2*Loop.arc n) - F (Loop.arc n)) =
      2 * π * slope F (Loop.arc n) (2*Loop.arc n) := by
  rw [slope_def_field,show 2*Loop.arc n-Loop.arc n = Loop.arc n by ring,← mul_div_assoc,
    eq_div_iff (angle_pos hn).ne']
  have hw := width hn
  unfold angleWidth at hw
  rw [mul_right_comm _ _ (Loop.arc n),mul_assoc 16 (n:ℝ),hw]
  ring

theorem value_anti (hs : StripEntropy S M) (h : Gap (R+r) r)
    (hn : 0 < n) (hl : n ≤ l) :
    value S R r l ≤ value S R r n := by
  have hl' := hn.trans_le hl
  have h₁ := angle_pos hn
  have h₂ := angle_pos hl'
  have h₃ := angle_small hn
  have h₄ := angle_small hl'
  have hle : Loop.arc l ≤ Loop.arc n :=
    div_le_div_of_nonneg_left pi_pos.le (by positivity) (by gcongr)
  have hu : Loop.arc l ∈ Icc 0 (π+π/2) := ⟨h₂.le, by linarith only [h₂,h₄]⟩
  have hv : Loop.arc n ∈ Icc 0 (π+π/2) := ⟨h₁.le, by linarith only [h₁,h₃]⟩
  have hu' : 2*Loop.arc l ∈ Icc 0 (π+π/2) := ⟨by positivity,h₄⟩
  have hv' : 2*Loop.arc n ∈ Icc 0 (π+π/2) := ⟨by positivity,h₃⟩
  have hc := concave hs h
  have ha := hc.antitoneOn_slope_lt hv' ⟨hu, by linarith⟩ ⟨hv, by linarith⟩ hle
  rw [slope_comm _ (2*Loop.arc n) (Loop.arc n),
    slope_comm _ (2*Loop.arc n) (Loop.arc l)] at ha
  have hb := hc.antitoneOn_slope_gt hu ⟨hu', by linarith⟩ ⟨hv', by linarith⟩
    (mul_le_mul_of_nonneg_left hle zero_le_two)
  rw [value, value, scaled _ hn, scaled _ hl']
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Lattice
end
