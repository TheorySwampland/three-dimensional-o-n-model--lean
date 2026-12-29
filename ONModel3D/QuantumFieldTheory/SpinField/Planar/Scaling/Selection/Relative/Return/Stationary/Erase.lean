module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Condition
import Mathlib.Tactic.Linarith

/-! The private block channel omits the origin in every coarse
report, so reverse prediction annihilates the ordinary erased core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Reference Reference.LocalTest Meet.Reading Meet.Reading.Orbit
open Packet.Field Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    (v : Model Q Δ m A)

local notation "R" => Meet.Reading.Orbit.step v.fixed

theorem central_support (S : Finset Site) : (0 : Site) ∉ v.K.support S := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,hij⟩ := mem_image.mp hi
  have hb : (0:ℤ) < width m := by
    exact_mod_cast (show 0 < width m from (by decide : 0 < 2).trans_le v.dimension)
  have hz (k : Fin 3) : (width m : ℤ) * i k + j k = 0 := by
    have he := congrFun hij k
    change width m • i k + j k = 0 at he
    rwa [nsmul_eq_mul] at he
  have hi0 : i = 0 := by
    funext k
    change i k = 0
    have hbox := v.interior j hj k
    have hm := hz k
    rcases lt_trichotomy (i k) 0 with hn|h0|hp
    · have hd := mul_le_mul_of_nonneg_left (show i k ≤ -1 by omega) hb.le
      linarith only [hd,hm,hbox,le_abs_self (j k)]
    · exact h0
    have hd := mul_le_mul_of_nonneg_left (show 1 ≤ i k by omega) hb.le
    linarith only [hd,hm,hbox,neg_le_abs (j k)]
  have hj0 : j = 0 := by
    simpa only [hi0,nsmul_zero,zero_add] using hij
  exact v.omitted (hj0 ▸ hj)

theorem central_hole (x : regular v.fixed) (hx : LocalTest.eliminate v.estimates 0 x = 0) :
    LocalTest.reverse v.estimates x = 0 := by
  apply Subtype.ext
  change R x.val = 0
  have hcond : condition v.q 0 x.val = 0 := congrArg Subtype.val hx
  have hword (S : Finset Site) (z : ↥S → A) :
      ⟪(Hilbert.tests v.q).word S z, R x.val⟫ = 0 := by
    rw [LocalTest.transfer v.fixed,LocalTest.pull_law]
    refine sum_eq_zero fun y _ => ?_
    rw [← condition_inner (central_support v S) y x.val,hcond,inner_zero_right,mul_zero]
  have havg (S : Finset Site) (z : ↥S → A) :
      (source v.fixed).average S z (R x.val) = 0 := by
    have ht := hword S z
    rw [inner_average v.fixed] at ht
    exact (mul_eq_zero.mp ht).resolve_left ((source v.fixed).positive S z).ne'
  have hloc (S : Finset Site) : (source v.fixed).localize S (R x.val) = 0 := by
    rw [Sample.localize_apply,Sample.projection]
    simp only [Tests.expand,havg,zero_smul,sum_const_zero]
  have hlim : Tendsto (fun n => (source v.fixed).localize (cubes.box n) (R x.val))
      atTop (𝓝 (R x.val)) := by
    simp only [Meet.Reading.Orbit.projection]
    exact Reverse.convergence (source v.fixed) v.fixed x.val
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hloc (cubes.box n)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
