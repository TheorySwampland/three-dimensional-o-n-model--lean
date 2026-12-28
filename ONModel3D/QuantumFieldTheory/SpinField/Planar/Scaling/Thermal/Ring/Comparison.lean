module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Normalize

/-! The two end cuts and the missing-sign alternatives on the actual
coloured lattice. The same constants apply at every large dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory NonGaussian
open Delete (observe doubleLaw cutBox)
open Delete.Bond (Sample)
open Thermal.Ring (inner radius)

variable {m d A C : ℝ}

/-- Each missing colour and sign can be paid for at either wall. -/
def SingleCut {B K : ℕ} (v : Belt Sample B K) (p : Wall.Pair) (n : ℕ) (m d A : ℝ) : Prop :=
  let a := (observe p B K n).trial v n m d
  ∀ b ∈ Set.Icc 0 betaChi, ∀ k e,
    (a.tilt v.spin (v.law n b)).real (a.miss k) ≤ A * a.read v.spin (v.law n b) e

/-- The fixed-placement test uses the induced finite graph and both
colours of the same infinite bond experiment. -/
def ColourAt (B K n : ℕ) : Prop :=
  ∀ b, ∀ hb : b ∈ Set.Icc 0 betaChi,
    Colour.Bound Prod.fst (doubleLaw B K n hb.1) (Delete.Bond.labels (cutBox B K n))
      (inner B K) n

theorem uniform_cut (ht : Current.BoundedTwist) (hm : 0 < m) (hA : 0 < A) (hC : 0 < C) :
    ∃ z : Cost, z.mass = m ∧ ∀ {B K n : ℕ} {p : Wall.Pair} {d : ℝ}
      (v : Belt Sample B K), v.spin = Prod.fst →
      (∀ b, v.law n b = Delete.law K (radius B K n) b) →
      Wall.Geometry p B K n → SingleCut v p n m d A →
      Delete.DoubleComparison p B K n d C → ColourAt B K n →
      ∀ b, ∀ hb : b ∈ Set.Icc 0 betaChi,
        Cut v ((observe p B K n).trial v n m d) z n b 0 (doubleLaw B K n hb.1) := by
  obtain ⟨D, hD, hdel⟩ := Delete.deletion ht
  obtain ⟨E, hE, hnorm⟩ := Restore.normalization ht
  let z : Cost := ⟨m, D, A, C * E, hm, hD, hA, mul_pos hC hE⟩
  refine ⟨z, rfl, ?_⟩
  intro B K n p d v hs hv hg hsing hd hc b hb
  have he := Delete.frame_local hs hg (Delete.miss B K n) m
  obtain ⟨hf, hcut⟩ := hdel v hs hv (observe p B K n) m d hg he b hb
  refine ⟨hf, hcut, ?_, ?_, ?_, Delete.pairing_double hs (hv b) hg hb.1⟩
  · exact fun k e => (hsing b hb k e).trans_eq (add_zero _).symm
  · exact hd.cut_double (z := z) hs (hv b) hg hb.1 (hnorm hg b hb) le_rfl le_rfl
  · exact Delete.double_colour hs hg hb.1 hm.le d (hc b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
