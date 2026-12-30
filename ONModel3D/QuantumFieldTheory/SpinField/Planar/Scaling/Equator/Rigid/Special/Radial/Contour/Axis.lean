module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Write both endpoint plates in the same intermediate plane, at
one quarter of the terminal separation. All three coordinates of
the triangular factorization stay strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Real (log exp)
open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {a s t u b : ℝ}

def front (a t : ℝ) := a / (2 - t)
def scale (a t : ℝ) := 4*a / (2 - t)^2
def last (t : ℝ) := 1 + 4*(1-t)/(2-t)

theorem scale_pos (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) : 0 < scale a t := by
  have : 0 < 2 - t := by linarith [ht.2]
  unfold scale
  positivity

theorem last_pos (ht : t ∈ Icc (0:ℝ) 1) : 0 < last t := by
  have : 0 < 2 - t := by linarith [ht.2]
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  unfold last
  positivity

theorem gap (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) : 0 < front a t - a/4 := by
  have h : 0 < 2 - t := by linarith [ht.2]
  rw [sub_pos,front,lt_div_iff₀ h]
  nlinarith [ht.1]

def wave (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (a : ℝ) (x : H) (t : ℝ) : H :=
  p (front a t - a/4) (l (log (scale a t)) (J.push (p (last t)) x))

variable (h : Heats J l p)
include h

theorem wave_bound (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (x : H) :
    ‖wave J l p a x t‖ ≤ ‖x‖ := by
  refine (h.contract _ (gap ha ht).le _).trans ?_
  rw [(l _).norm_map,J.push_apply,J.act.norm_map]
  exact (h.contract _ (last_pos ht).le _).trans_eq (J.act.norm_map _)

theorem uncut (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (x : H) :
    p (a/4) (wave J l p a x t) =
      p (front a t) (l (log (scale a t)) (J.push (p (last t)) x)) := by
  rw [wave,← h.add _ _ (by positivity) (gap ha ht).le,add_sub_cancel]

omit h in
theorem wave_one (a : ℝ) (x : H) :
    wave J l p a x 1 = p (a - a/4) (l (log (2*(2*a))) (J.push (p 1) x)) := by
  norm_num [wave,front,scale,last,show (4:ℝ)*a = 2*(2*a) by ring]

theorem wave_zero (ha : 0 < a) (x : H) :
    ‖wave J l p a x 0‖ ≤ ‖p 1 (l (log ((2:ℝ)⁻¹)) (p 1 (J.act x)))‖ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  refine (h.contract _ (gap ha h₀).le _).trans_eq ?_
  rw [(l _).norm_map,J.push_apply,J.act.norm_map,show last 0 = 3 by norm_num [last],
    h.back _ zero_le_one, (l _).norm_map,Real.exp_neg,Real.exp_log (by norm_num),
    inv_inv,mul_one,← h.add _ _ (by norm_num) zero_le_one]
  norm_num

omit h
variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {P : Set H} {Ω : H} {C : Conjugation H} {m : H →L[ℂ] H}
    (S : Stage M D P Ω J C l p) (q : Heated M D P C (unitRadial J l p) m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

theorem initial (ha : 0 < a) (x : (fiber q I hI).E) :
    ‖wave J l p a (value q I hI x) 0‖ ≤ ‖(motion S q I hI).initial x‖ := by
  rw [← value_norm q I hI]
  change _ ≤ ‖value q I hI (tick S q I hI
    (spread S q I hI (2:ℝ)⁻¹ (tick S q I hI (mirror S q I hI x))))‖
  rw [value_tick,value_spread,value_tick,value_mirror]
  exact wave_zero S.heats ha _

theorem terminal (a : ℝ) (x : (fiber q I hI).E) :
    wave J l p a (value q I hI x) 1 =
      p (a - a/4) (value q I hI ((motion S q I hI).terminal (2*a) x)) := by
  rw [wave_one,value_terminal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour
end
