module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Dense
public import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Ring

/-! In the smaller chart, a second disk factorization removes the opposite translation and leaves only a translation and dilation before a disk automorphism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar

open Real (exp log)

variable {b t K : ℝ}

open Rigid.Special.Axis.Dilation (Space Speed core unit core_mono core_translate)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk disk_standard
  disk_dilate cones heats)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular (unitary standard automorphism)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (S : Space G T V) (h : Speed G T)

local notation "d₁" => disk_standard h one_pos
local notation "u₁" => unitary (standard (d₁).1 (d₁).2)

include S

theorem initial (hb : |b| < 1) :
    u₁ (angle b) * scaling h (log (1/2)) =
      clock T b * scaling h (width b) * clock T (-(b/2)) * u₁ (angle (b/2)) := by
  rw [angle,angle,disk_word S h hb,disk_word S h (half_lt hb),
    mul_assoc _ (turn _ _) _,opposite_slide S h,Real.exp_log (half_pos one_pos),
    show 1/2*b = b/2 by ring]
  rw [width,sub_eq_add_neg (_+_) _,(scaling h).add,(scaling h).add,(scaling h).neg,(clock T).neg]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem word (hb : |b| < 1) :
    u₁ (angle b) * scaling h (log (1/2)) =
      clock T (offset b) * scaling h (width b) * u₁ (angle (b/2)) := by
  rw [initial S h hb,mul_assoc (clock T b) _ (clock T _),(cones h S).scale,
    ← mul_assoc (clock T b) (clock T _),← (clock T).add]
  rfl

theorem translated (s r : ℝ) :
    conjugate (clock T s) (disk G r) ≤ disk G (r+|s|) := by
  change conjugate (UniqueCFT.Modular.Table.translation T (s • unit))
    (G.net.alg (core r)) ≤ G.net.alg (core (r+|s|))
  rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
  exact G.net.mono (core_translate r s)

theorem inner (ht : |t| ≤ K+2) :
    conjugate (u₁ t) (disk G (1/2)) ≤ disk G (1-gap K) := by
  obtain ⟨b,hb,rfl⟩ := coordinate t
  have he : disk G (1/2) = conjugate (scaling h (log (1/2))) (disk G 1) := by
    rw [disk_dilate h S,Real.exp_log (half_pos one_pos),mul_one]
  rw [he,← conjugate_mul,word S h hb,conjugate_mul,automorphism,
    conjugate_mul,disk_dilate h S,mul_one]
  exact (translated S _ _).trans (G.net.mono (core_mono (fits hb ht)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar
end
