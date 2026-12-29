module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Refine
import Mathlib.Tactic.Linarith

/-! Each iterated difference of a letter table is again a genuine
finite table. The order of cancellation in the radial Hilbert space
is uniform in the box and the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Meet.Reading Stress
open Equator.Rigid (normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Critical.Interaction (radius)
open Letter.Packet.Field
open Stress.Insertion.Radial (Band)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m n : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {f : (↥(box n) → A) → ℝ}

theorem table (hx : x.val = (Hilbert.tests v.q).expand (box n) f)
    (hh : d < 1 ∨ (v.cylinder f).read v.system ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ (d-1))ᗮ)
    (u : Site) :
    ∃ N : ℕ, ∃ g : (↥(box N) → A) → ℝ,
      (shiftMap v.fixed v.homogeneous u x - x).val = (Hilbert.tests v.q).expand (box N) g ∧
      (v.cylinder g).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ d)ᗮ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max ‖u‖ (radius (embed u)))
  obtain ⟨g,hg,he⟩ := Low.Observation.shifted hx u ((le_max_left _ _).trans hk.le)
  have hs : box n ⊆ box (n+k) := cubes.increase (Nat.succ_le_succ (Nat.le_add_right _ _))
  let y := f ∘ project hs
  refine ⟨n+k,g-y,?_,?_⟩
  · change (shiftMap v.fixed v.homogeneous u x).val - x.val = _
    rw [hg,hx,(Hilbert.tests v.q).expand_refine hs,Tests.expand_sub]
  have hr : (Model.ball n).val + radius (embed u) ≤ (Model.ball (n+k)).val := by
    change 2*((n:ℝ)+1) + radius (embed u) ≤ 2*(((n+k:ℕ):ℝ)+1)
    rw [Nat.cast_add]
    linarith only [(le_max_right _ _).trans hk.le,Nat.cast_nonneg (α := ℝ) k]
  refine difference v.system (v.cylinder f) (v.cylinder (g-y)) hr ?_ hh
  have hy := mean_refine v.W hs (f := f) (g := y) fun _ => rfl
  rw [← he,hy]
  funext ω
  simp only [mean,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem tower (hx : x.val = (Hilbert.tests v.q).expand (box n) f)
    (u : Site) (k : ℕ) :
    ∃ N : ℕ, ∃ g : (↥(box N) → A) → ℝ,
      (((shiftMap v.fixed v.homogeneous u - 1)^(k+1)) x).val =
        (Hilbert.tests v.q).expand (box N) g ∧
      (v.cylinder g).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ k)ᗮ := by
  induction k with
  | zero =>
    rw [zero_add,pow_one]
    exact table hx (Or.inl (by simp)) u
  | succ k ih =>
    obtain ⟨N,g,hg,hh⟩ := ih
    rw [pow_succ']
    exact table hg (Or.inr (by simpa only [Nat.cast_succ,add_sub_cancel_right] using hh)) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
