module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Exchange
import Mathlib.Tactic.Linarith

/-! Subtract the two endpoint estimates against a single intermediate model. -/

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


theorem late (s : Scene hν hS hp) (hγ : 0 < γ) (N : ℕ) (D : ℝ) :
    s.Late fun z => D ≤ γ*s.depth z.L z.R z.j ∧
      N ≤ Equator.Quiet.Profile.width z.j ∧ 2 ≤ s.depth z.L z.R z.j := by
  refine (Scene.Late.deep s (max (D/γ) (max N (2:ℝ)))).mono ?_
  intro z hz he
  obtain ⟨hx,hm⟩ := max_le_iff.mp he
  obtain ⟨hn,h₂⟩ := max_le_iff.mp hm
  have hj : s.depth z.L z.R z.j ≤ z.j := (min_le_right ..).trans
    ((min_le_left ..).trans (sub_le_self _ hz.2.1))
  have hh := (hn.trans hj).trans ((show (z.j:ℝ) ≤ exp z.j by
    linarith only [add_one_le_exp (z.j:ℝ)]).trans (Nat.le_ceil _))
  exact ⟨(div_le_iff₀' hγ).mp hx,Nat.cast_le.mp hh,h₂⟩

def Seam (s : Scene hν hS hp) (r : Rates) (γ C : ℝ) :=
  s.Late fun z => ∀ a ∈ Peak.Exchange.band (γ*s.depth z.L z.R z.j),
    |value s r z.L z.R z.j 1 a - value s r z.L z.R (z.j+1) 0 a| ≤
      C*exp (-(2*(γ*s.depth z.L z.R z.j)))

theorem Budget.seam (h : Budget r k γ) (ha : Spot.Tracking hν C k N)
    (hC : 1 ≤ C) {D : ℝ} (hd : C+C ≤ D) : Seam s r γ D := by
  refine (late s h.positive N 2).mono ?_
  rintro z hz ⟨hx,hn,hm⟩ a hv
  let x := γ*s.depth z.L z.R z.j
  have hx' : x ≤ 2*x := by unfold x; linarith only [hx]
  have hnext : x ≤ 2*(γ*s.depth z.L z.R (z.j+1)) :=
    (div_le_iff₀' two_pos).mp (Peak.Exchange.next_window s.initial.A.power h.positive hm)
  have hv' := Peak.Exchange.band_mono hx' hv
  have h₁ := h.estimate (s := s) (L := z.L) (R := z.R) (j := z.j)
    ha hz.2.1 hx hx' hn (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) a hv'
  have h₂ := h.at_zero (s := s) (L := z.L) (R := z.R) (j := z.j+1)
    ha hz.2.1 hx hnext (hn.trans (width_mono (Nat.cast_le.mpr (Nat.le_succ _)))) a hv'
  rw [Nat.cast_add,Nat.cast_one,abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul hd (exp_le_exp.mpr (by linarith only [hx])) (exp_pos _).le
    ((add_nonneg (zero_le_one.trans hC) (zero_le_one.trans hC)).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
