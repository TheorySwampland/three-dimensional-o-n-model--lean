module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Deviation
import Mathlib.Tactic.Linarith

/-! In the singleton replica it suffices to compare the actual
private updates on the measured rows. The common suffix of the
atom contributes exactly the terminal channel ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Real (exp)

variable {C : ℝ}

def Small (ρ : Tier.Route B (Word B m)) (r : Experiment.Rows L B) (S : Finset L.Index)
    (C : ℝ) : Prop :=
  ∀ i z, ∀ hz : (i+1,z) ∈ L.nodes, Sum.inr ⟨(i+1,z),hz⟩ ∈ S →
    ∀ w a, (ρ.kernel w).mass a ≤ exp C * (r.rule i z w).mass a

theorem small {κ : ℝ} (hc : 0 ≤ C) (hk : ∀ w a, κ ≤ (ρ.kernel w).mass a / 2)
    (h : ∀ i z, ∀ hz : (i+1,z) ∈ L.nodes, Sum.inr ⟨(i+1,z),hz⟩ ∈ S →
      ∀ w a, |(ρ.kernel w).mass a - (r.rule i z w).mass a| ≤ C*κ)
    (ht : C ≤ 1) : Small ρ r S C := by
  intro i z hz hs w a
  have he := (le_abs_self _).trans (h i z hz hs w a)
  have hx := (mul_le_mul_of_nonneg_left (hk w a) hc).trans
    (mul_le_of_le_one_left (half_pos ((ρ.kernel w).positive a)).le ht)
  have hu : κ ≤ (r.rule i z w).mass a := by linarith only [he,hx,hk w a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp C) ((r.rule i z w).positive a).le)
  linarith only [he,mul_le_mul_of_nonneg_left hu hc]

theorem Small.row (h : Small ρ r S C) (hc : 0 ≤ C) (t : Balance.Track B ρ J b G) :
    ∀ j η x, (((restore r ∅ ρ.kernel).book t).kernel j η x).mass (x j) ≤
      (if j ∈ S then exp C else 1) * (((restore r S ρ.kernel).book t).kernel j η x).mass (x j) := by
  have h₀ (j : L.Index) : 1 ≤ if j ∈ S then exp C else 1 := by
    split
    · exact Real.one_le_exp_iff.mpr hc
    exact le_rfl
  rintro (j|⟨⟨_|i,z⟩,hz⟩) η x
  · exact le_mul_of_one_le_left ((r.sensor j.1 j.2 η).positive _).le (h₀ _)
  · exact le_mul_of_one_le_left ((J (L.input x z)).positive _).le (h₀ _)
  let w := L.word b i x z
  let u : U := x (.inr ⟨(i+1,z),hz⟩)
  change (History.retarget t ((restore r ∅ ρ.kernel).rule i z) w).mass u ≤
    (if Sum.inr ⟨(i+1,z),hz⟩ ∈ S then exp C else 1) *
      (History.retarget t ((restore r S ρ.kernel).rule i z) w).mass u
  by_cases hs : Sum.inr ⟨(i+1,z),hz⟩ ∈ S
  · simp only [restore,dite_eq_left hz,notMem_empty,ite_false,ite_eq_left hs,History.retarget_self]
    change (J w).mass u ≤ exp C * ((J w).mass u *
      ((r.rule i z w).mass (b u)/(ρ.kernel w).mass (b u)))
    rw [mul_left_comm,← mul_div_assoc]
    exact le_mul_of_one_le_right ((J w).positive _).le
      ((one_le_div ((ρ.kernel w).positive _)).mpr (h _ _ hz hs w _))
  simp only [restore,dite_eq_left hz,notMem_empty,ite_false,ite_eq_right hs,one_mul,le_refl]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
