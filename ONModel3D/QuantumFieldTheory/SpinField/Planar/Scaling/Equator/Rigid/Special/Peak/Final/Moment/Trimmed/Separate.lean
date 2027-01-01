module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside the short gate each source separately pays an
arbitrarily high inverse power of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

theorem distant (h : Guard.Room F Y v M a q p C l H R f g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ)
    (_hz : ℓ < ‖F.position z‖) (hZ : 0 < Z)
    (he : 1 ≤ Z/ℓ^j ∨ (10^8 ≤ ℓ ∧ ∀ t ∈ Icc (0:ℝ) 1,
      F.Pairing (affine f g t) z (radius F z) (radius F z) (Z/ℓ^j))) :
    |delta F v a f ω g t z| ≤ allowance R Z ℓ j := by
  have hh : 0 ≤ allowance R Z ℓ j := by unfold allowance; positivity
  rcases he with he|⟨_,he⟩
  · exact (modest h ht hd he).trans (half_le_self hh)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |single F v a (affine f g t) ω z (false,false)| ≤ allowance R Z ℓ j/4 :=
    (single_le (paid h ht hd (false,false)) (he t ht)).trans
      (radial (le_trans (by norm_num) h.budget.base) hZ hl j)
  have hi := hf 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at hi
  exact (abs_sub ..).trans ((add_le_add (hf t ht) hi).trans (by linarith only [hh]))

theorem both_far (h : Screened F w f f' g ℓ Z j) (hi : w.a ≤ ‖F.position z‖)
    (hz : ℓ < ‖F.position z‖) :
    1 ≤ Z/ℓ^j ∨ (10^8 ≤ ℓ ∧ ∀ t ∈ Icc (0:ℝ) 1,
      Shelter.Split F z (affine f' g t) (affine f g t) (radius F z) (Z/ℓ^j)) := by
  rcases h with h|h
  · exact Or.inl h
  have hl := (h 0 ⟨le_rfl,zero_le_one⟩).size
  exact Or.inr ⟨hl,fun t ht => ((h t ht).split z hi).1
    (by linarith only [hz,hl,gap hl])⟩

theorem left_far (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ)
    (hz : ℓ < ‖F.position z‖) (hZ : 0 < Z) (he : Screened F w f f' g ℓ Z j) :
    |delta F w a f ω g t z| ≤ allowance R Z ℓ j := by
  apply distant h ht hd hl hz hZ
  exact (both_far he h.inner hz).imp_right fun ⟨hh,hf⟩ => ⟨hh,fun t ht => (hf t ht).2⟩

theorem right_far (h : Guard.Room F Y (shrink w ℓ) M a q p C l H R f' g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (hl : 0 < ℓ)
    (hz : ℓ < ‖F.position z‖) (hZ : 0 < Z) (he : Screened F w f f' g ℓ Z j) :
    |delta F (shrink w ℓ) a f' ω g t z| ≤ allowance R Z ℓ j := by
  apply distant h ht hd hl hz hZ
  exact (both_far he h.inner hz).imp_right fun ⟨hh,hf⟩ => ⟨hh,fun t ht => (hf t ht).1⟩

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
