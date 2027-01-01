module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Tracking
import Mathlib.Tactic.Linarith

/-! Use one reference radius for the original and the advanced visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


theorem range {a : ℝ} (hx : 0 ≤ x) (ha : a ∈ Peak.Exchange.band x) :
    Optics.Range (exp x) a := by
  have hp := (exp_pos _).trans_le ha.1
  have hl := ha.1
  rw [exp_neg] at hl
  exact ⟨one_le_exp hx,hp,ha.2,(inv_anti₀ (inv_pos.mpr (exp_pos _)) hl).trans_eq (inv_inv _)⟩

def model (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (x t a : ℝ) :=
  Spot.reference hν t (R := exp (rate k*x)) (exp_pos _) a

theorem Budget.estimate (h : Budget r k γ) (ha : Spot.Tracking hν C k N)
    (hL : 0 ≤ L) (hx : 2 ≤ x) (hm : x ≤ 2*(γ*s.depth L R j))
    (hn : N ≤ Equator.Quiet.Profile.width j) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ a ∈ Peak.Exchange.band (2*x),
    |value s r L R j t a - model hν k x (j+t) a| ≤ C * exp (-(4*x)) := by
  obtain ⟨p,hd⟩ := h.setup hL hx hm ht
  intro a hv
  have hw := hn.trans (width_mono (le_add_of_nonneg_right ht.1))
  have he := ha rfl p (exp_pos _) hd hw (range (by linarith only [hx]) hv) (exp_pos _)
  rw [mul_assoc,paid] at he
  exact he

theorem Budget.at_zero (h : Budget r k γ) (ha : Spot.Tracking hν C k N)
    (hL : 0 ≤ L) (hx : 2 ≤ x) (hm : x ≤ 2*(γ*s.depth L R j))
    (hn : N ≤ Equator.Quiet.Profile.width j) :
    ∀ a ∈ Peak.Exchange.band (2*x),
    |value s r L R j 0 a - model hν k x j a| ≤ C * exp (-(4*x)) := by
  have he := h.estimate ha hL hx hm hn (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rwa [add_zero] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
