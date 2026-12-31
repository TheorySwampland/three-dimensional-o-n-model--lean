module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Recover spatial decay for the high part using only an ordinary
moment estimate on the remainder and a crude bound on the whole input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

variable {x : Base β K p}

section

open Meet.Reading.Orbit.Moment (two_le)

variable {α P : ℝ}

def highCost (C B D : ℝ) := 2*B+(D+C*(D+B))

theorem highCost_pos (hC : 0 ≤ C) (hB : 0 < B) (hD : 0 ≤ D) : 0 < highCost C B D := by
  unfold highCost
  positivity

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem low_norm (hk : 2 ≤ k) (he : 0 ≤ e) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hv : NormLE p k (D*exp (e*i)) V) (hm : NormLE p k (B*exp (-(b*i))) (V-W)) :
    ‖W‖ ≤ (D+B)*exp (e*i) := by
  have hh : exp (-(b*i)) ≤ exp (e*i) :=
    Real.exp_le_exp.mpr ((neg_nonpos.mpr (by positivity)).trans (by positivity))
  have ht := ((two_le hk hm.1).trans hm.2).trans (mul_le_mul_of_nonneg_left hh hB)
  rw [add_mul,← sub_sub_cancel V W]
  exact (norm_sub_le ..).trans (add_le_add ((two_le hk hv.1).trans hv.2) ht)

theorem Band.remainder (g : Band x k a c C) (hk : 2 ≤ k)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : α ≤ b) (hs : Separates b (min d c) e α)
    (hv : Slim x.strict k d (D*exp (e*i)) V) (hw : W ∈ g.space)
    (hm : NormLE p k (B*exp (-(b*i))) (V-W)) :
    Slim x.strict k α (highCost C B D*exp (-(α*i))) (V-W) := by
  have h₁ := (g.smooth W hw).mono (min_le_right d c)
    (mul_le_mul_of_nonneg_left (low_norm hk he hb hB hv.whole hm) hC)
  have h₂ := (hv.mono (min_le_left d c) le_rfl).add (by omega) (h₁.neg (by omega))
  rw [← sub_eq_add_neg,← mul_assoc C,← add_mul] at h₂
  exact absorb (by omega) ha hs hB (by positivity) h₂ hm

end

/-! The gradient is linear on vectors with exponential layer tails.
Its norm has a common price at fixed exponent. -/

section

variable {α P : ℝ}

def RootBound (d P : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m k : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} (x : Base β K p) {V : Hilbert p} {D : ℝ},
    2 ≤ k → 0 < D → Slim x.strict k d D V → ‖x.root V‖ ≤ P*D

theorem root_bound (hd : 0 < d) : ∃ P > (0:ℝ), RootBound d P := by
  obtain ⟨C,hC,hu⟩ := Contact.gradient_budget (half_pos hd)
  have he : 0 < 1-exp (-(d/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hd)))
  refine ⟨C*exp d*(1-exp (-(d/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ m k p β K x V D hk hD hv
  have ht := (slim_lower hv (by omega) hk).decays (by decide) hd
  exact (hu x.homogeneous (by positivity) ht).trans_eq (by ring)

omit [Nonempty A] in
theorem root_split (hk : 2 ≤ k) (hd : 0 < d) (hc : 0 < c) (he : 0 < e)
    (hv : Slim x.strict k d D V) (hw : Slim x.strict k c C W)
    (hz : Slim x.strict k e E (V-W)) : x.root W = x.root V - x.root (V-W) := by
  have h₀ : W + (V-W) = V := by abel
  have h₁ := (slim_lower hw (by omega) hk).decays (by decide) hc
  have h₂ := (slim_lower hz (by omega) hk).decays (by decide) he
  have h₃ := (slim_lower hv (by omega) hk).decays (by decide) hd
  rw [← h₀] at h₃
  have hu := Contact.gradient_add x.strict x.homogeneous (half_pos hc) (half_pos he)
    (half_pos hd) h₁ h₂ h₃ 0
  rw [h₀] at hu
  exact eq_sub_of_add_eq hu.symm

end

/-! The low part is small because the complete gradient is small
and the already controlled high part has a small gradient. -/

section

variable {α P : ℝ}

def jointCost (C P B D E : ℝ) :=
  C*(C*(E+P*highCost C B D))+highCost C B D

theorem jointCost_pos (hC : 0 ≤ C) (hP : 0 ≤ P) (hB : 0 < B) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 < jointCost C P B D E := by
  have hh := highCost_pos hC hB hD
  unfold jointCost
  positivity

theorem Band.detect (g : Band x k a c C) (hk : 2 ≤ k)
    (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (he : 0 ≤ e) (hb : 0 < b)
    (hB : 0 < B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hα : 0 < α) (ha : α ≤ b) (ha' : α ≤ min d c) (hs : Separates b (min d c) e α)
    (hp : RootBound α P)
    (hv : Slim x.strict k d (D*exp (e*i)) V) (hw : W ∈ g.space)
    (hm : NormLE p k (B*exp (-(b*i))) (V-W))
    (ht : ‖x.root V‖ ≤ E*exp (-(b*i))) :
    Slim x.strict k α (jointCost C P B D E*exp (-(α*i))) V := by
  have hh := g.remainder hk hC he hb.le hB.le hD ha hs hv hw hm
  have hg := hp x hk (mul_pos (highCost_pos hC hB hD) (Real.exp_pos _)) hh
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg i)))) hE)
  have hz : ‖W‖ ≤ C*((E+P*highCost C B D)*exp (-(α*i))) := by
    refine (g.detected W hw).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [root_split hk hd hc hα hv (g.smooth W hw) hh]
    exact (norm_sub_le ..).trans ((add_le_add ht' hg).trans_eq (by ring))
  have hu := ((g.smooth W hw).mono (ha'.trans (min_le_right _ _))
    (mul_le_mul_of_nonneg_left hz hC)).add (by omega) hh
  rw [show W+(V-W) = V by abel] at hu
  exact hu.mono le_rfl (le_of_eq (by unfold jointCost; ring))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
