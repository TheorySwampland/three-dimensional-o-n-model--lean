module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leave enough room on both sides of a signed change of visit. The original depth works for all the normalized diagrams simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration

open Filter Finset Network Meet Real
open Network.Flow (Frame Fit)
open Meet.Weight (actual threshold start)
open Reconcile.Projection (ShortRange)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}
    {κ : Type} {F : Frame κ} {b l s j : ℕ}

open Depth (move)
variable {D : ℝ} {i : ℤ} {z : ℝ}

def offset (j : ℕ) (i : ℤ) := ((j:ℤ)+i).toNat

structure Interval (w J : ℕ → ℝ) (s j : ℕ) (i : ℤ) (D z : ℝ) : Prop where
  time : (offset j i : ℤ) = j+i
  short : i.natAbs ≤ offset j i
  left : j ≤ 2*offset j i
  right : offset j i ≤ 2*j
  allowed : (i.natAbs : ℝ) ≤ Meet.Weight.threshold w J s
  first : i.natAbs ≤ actual w J s
  last : j ≤ actual w J s
  size : z ≤ Meet.Weight.threshold w J (move i s)
  inside : offset j i ∈ Icc (Meet.Weight.start D z) (actual w J (move i s))

theorem margin (hw : PositiveScale g w) (h : ShortRange g w H) (A : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, 2*H s ≤ depth w d s ∧
      ∀ z : ℝ, z ≤ A * Meet.window w s → 2*(D*(1+z)) ≤ depth w d s := by
  obtain ⟨B,hB⟩ := h
  filter_upwards [eventually_ge_atTop (2*B),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(D*(1+(A:ℝ))))] with d hd ht
  filter_upwards [hw.large,hB] with s hs hb
  have h₀ := zero_le_one.trans hs
  constructor
  · refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) h₀).trans (lower_depth w d s)))
    push_cast
    linarith only [hb]
  intro z hz
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht h₀).trans (lower_depth w d s))
  have hz' : 1+z ≤ (1+(A:ℝ))*Meet.window w s := by rw [add_mul,one_mul]; exact add_le_add hs hz
  rw [mul_assoc 2 (D*_),mul_assoc D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' (zero_le_one.trans hD))
    (by norm_num)

theorem window (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (h : ShortRange g w H) (A : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, ∀ i : ℤ, i.natAbs ≤ H s →
      ∀ z : ℝ, z ≤ A * Meet.window w s → Interval w J s (depth w d s) i D z := by
  have hr := Coupling.graph_room hw hJ
  filter_upwards [margin hw h A hD] with d hd
  filter_upwards [hd,h.inside hw hJ,h.window_le hw hJ hu hn,hw.upper_depth d,hr.interior d,
    h.move hw hJ (hr.graphs (2*A)),h.move hw hJ (hr.interior (4*(d+1)))] with
    s hs ht hh he hm hv hx i hi z hz
  have hu' := hh i hi
  have hl : 2*i.natAbs ≤ depth w d s := (Nat.mul_le_mul_left 2 hi).trans hs.1
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hi
  refine ⟨by unfold offset; omega,by unfold offset; omega,by unfold offset; omega,
    by unfold offset; omega,ha.trans ht,by omega,hm,?_,mem_Icc.mpr ⟨?_,?_⟩⟩
  · refine hz.trans ((mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)).trans (le_trans ?_
      (hv i hi)))
    push_cast
    exact le_of_eq (by ring)
  · have hk : depth w d s ≤ 2*offset (depth w d s) i := by unfold offset; omega
    have hk' := Nat.cast_le (α:=ℝ) |>.mpr hk
    push_cast at hk'
    exact Nat.ceil_le.mpr (by linarith only [hk',hs.2 z hz])
  · refine le_trans (show offset (depth w d s) i ≤ 2*depth w d s by unfold offset; omega)
      (le_trans ?_ (hx i hi))
    refine Nat.cast_le (α:=ℝ) |>.mp (le_trans ?_ (lower_depth w _ _))
    push_cast
    linarith only [he,mul_le_mul_of_nonneg_left hu' (show 0 ≤ (d:ℝ)+1 by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration
end
