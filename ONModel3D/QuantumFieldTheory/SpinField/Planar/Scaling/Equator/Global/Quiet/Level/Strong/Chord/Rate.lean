module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative parameters for the common chord. The relative
radius of the deleted balls depends only on the logarithmic width
parameter, independently of the size of the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Set Real Hinge
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt join)

def ratio : ℝ := 1/16000
def depth : ℝ := 1/10^20
def limit : ℝ := 1/10000000000
def hole (p s : ℝ) := Hinge.width (p/1000) (4*s) / 100

theorem scale : Scale ratio depth limit := by
  constructor <;> norm_num [Set.mem_Ioc,ratio,depth,limit]

variable {p s t R : ℝ}

theorem smaller (p : ℝ) : ratio * (16*p) = p/1000 := by unfold ratio; ring

theorem small_param (h : Size depth limit (16*p) s) : p ∈ small := by
  constructor
  · linarith only [h.length.1]
  have hh := h.length.2
  unfold limit at hh
  linarith only [hh]

theorem length_param (hp : p ∈ small) : p/1000 ∈ Ioc (0:ℝ) (p/100) := by
  constructor <;> linarith only [hp.1]

theorem width_next (h : Size depth limit (16*p) s) :
    Hinge.width (p/1000) (4*s) ∈ Ioc (0:ℝ) (p/1000/1000000) := by
  have hp := small_param h
  have hi := h.next scale
  rw [smaller] at hi
  refine ⟨width_pos hi.length.1 _,hi.width_le.trans ?_⟩
  unfold depth
  linarith only [mul_le_mul_of_nonneg_right (short hp) hp.1.le,hp.1]

theorem shift_param (h : Size depth limit (16*p) s) :
    shift p (Hinge.width (16*p) s) ∈ Ioc (0:ℝ) 1 :=
  shift_small (small_param h) (width_pos h.length.1 _) (h.width_le.trans
    (mul_le_mul_of_nonneg_right (show depth ≤ 1/8192 by norm_num [depth]) (sq_nonneg _)))

theorem hole_small (h : Size depth limit (16*p) s) : hole p s ∈ Ioo (0:ℝ) (p/128) := by
  unfold hole
  have hh := width_next h
  constructor <;> linarith only [hh.1,hh.2]

theorem parameters (h : Size depth limit (16*p) s) (hR : R ∈ Ioo (p/16) (p/8))
    (ht : t ∈ Ioo (hole p s) (2*hole p s)) :
    Fit p (p/1000) (Hinge.width (p/1000) (4*s)) R t := by
  refine ⟨small_param h,length_param (small_param h),width_next h,hR,ht.1,?_⟩
  unfold hole at ht
  linarith only [ht.2]

theorem price_eq (hp : p ∈ small) (s L : ℝ) :
    shift p (Hinge.width (16*p) s) * (L * s^16) = (8192*L) * cost (16*p) s := by
  have hh := hp.1
  unfold shift Hinge.width Hinge.cost
  field_simp
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Terminal (x : H) (M : Set ℂ → VonNeumannAlgebra H) (L : ℝ) : Prop :=
  ∀ p ∈ small, ∀ s : ℝ, 1 ≤ s → ∀ t ∈ Ioo (hole p s) (2*hole p s),
    chargeAt x (left M p (-12)) (join (left M p (-12)) (M (observer p t)))
      (M (wall (cap p))) ≤ ENNReal.ofReal (L*s^16)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
