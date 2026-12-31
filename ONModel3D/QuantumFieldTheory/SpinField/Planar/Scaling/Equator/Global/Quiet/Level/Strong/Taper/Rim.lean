module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Seam
import Mathlib.Tactic.Linarith

/-! The transverse levels are contained in finite unions
of lines even at the slope changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open Refined.Cell (Seam)

theorem absolute_rim (m : Seamless 𝓜) {f : ℂ → ℝ} (hf : Continuous f)
    (h : ∀ x : ℝ, Seam 𝓜 {z | f z = x}) (a : ℝ) :
    Seam 𝓜 {z | |f z| = a} := by
  refine ((h a).union (h (-a))).mono m ?_ (isClosed_eq hf.abs continuous_const)
  rintro z (hz : |f z| = a)
  rcases le_total 0 (f z) with he|he
  · exact .inl ((abs_of_nonneg he).symm.trans hz)
  right
  change f z = -a
  rw [← hz,abs_of_nonpos he,neg_neg]

theorem box_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (a : ℝ) :
    Seam 𝓜 {z | box p b z = a} := by
  have hx := absolute_rim m Complex.continuous_re (Biarc.line_re m hr) (a+center p b)
  have hy := absolute_rim m Complex.continuous_im (Biarc.line_im m hr) (a+p/2)
  refine (hx.union hy).mono m ?_ (isClosed_eq (box_lip p b).continuous continuous_const)
  rintro z (hz : box p b z = a)
  unfold box at hz
  rcases max_choice (|z.re|-center p b) (|z.im|-p/2) with he|he
  · exact .inl (sub_eq_iff_eq_add.mp (he.symm.trans hz))
  exact .inr (sub_eq_iff_eq_add.mp (he.symm.trans hz))

theorem cut_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (a : ℝ) :
    Seam 𝓜 {z | |cut p b z| = a} := by
  refine absolute_rim m (cut_lip p b).continuous (fun x => ?_) a
  have hs := box_rim (p := p) (b := b) m hr
  refine ((hs x).union ((hs (1000*(x+60*b))).union (hs (1000*(x-60*b))))).mono m ?_
    (isClosed_eq (cut_lip p b).continuous continuous_const)
  rintro z (hz : cut p b z = x)
  unfold cut soften at hz
  let y := box p b z
  rcases min_choice (max y (y/1000-60*b)) (y/1000+60*b) with he|he
  · have hh : max y (y/1000-60*b) = x := he.symm.trans hz
    rcases max_choice y (y/1000-60*b) with hu|hu
    · exact .inl (hu.symm.trans hh)
    exact .inr (.inl (show y = 1000*(x+60*b) by linarith only [hu.symm.trans hh]))
  have hh : y/1000+60*b = x := he.symm.trans hz
  exact .inr (.inr (show y = 1000*(x-60*b) by linarith only [hh]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
