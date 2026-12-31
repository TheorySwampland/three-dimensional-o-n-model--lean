module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Kelvin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Move a compact family from any centered chart to the common
reference chart. The scalar is the local unit ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {I : Type} [Fintype I] {Q : FieldLaw 2}
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

variable {z : Space}

theorem Joint.restrict {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}
    (a : Joint Q Δ f g D T w) (he : E ⊆ D) (hs : ∀ i, tsupport ⇑(f i) ⊆ E)
    (ht : Set.EqOn T S E) (hw : Set.EqOn w v E) : Joint Q Δ f g E S v := by
  refine ⟨a.law,a.compact,fun i y hy => ?_,fun i x hx => ?_⟩
  · obtain ⟨x,hx,rfl⟩ := a.support i hy
    exact ⟨x,hx,(ht (hs i hx)).symm⟩
  rw [← ht hx,← hw hx,a.point i x (he hx)]

def quotient (z : Space) (x : Point 2) := unit x / unit (change z north x)

theorem quotient_pos (z : Space) (x : Point 2) : 0 < quotient z x :=
  div_pos (unit_pos _) (unit_pos _)

theorem quotient_eq (hz : ‖z‖ = 1) (hn : z ≠ north) {x : Point 2} (hx : x ∈ openDomain z north) :
    modulus z * factorAt (x - pole z) = quotient z x := by
  have hv := unit_pos (change z north x)
  have hw := unit_pos (pole z)
  have hr : 0 < QFTInfra.Foundation.radius (x - pole z) :=
    UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr (pole_avoid hz hn hx))
  rw [modulus,factorAt,quotient]
  field_simp
  linarith only [pole_factor hz hn hx]

theorem joint_switch (hc : ConformalLaw Q Δ) (hz : ‖z‖ = 1)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hs : ∀ i, tsupport ⇑(f i) ⊆ openDomain z north) :
    ∃ g, Joint Q Δ f g (openDomain z north) (change z north) (quotient z) := by
  by_cases hn : z = north
  · subst z
    refine ⟨f,(joint_identity Q Δ hf).restrict (Set.subset_univ _) hs ?_ ?_⟩
    · intro x _
      exact (coord_chart north x).symm
    intro x _
    simp only [quotient,change,coord_chart,div_self (unit_pos x).ne']
  let a := joint_move hc hf ⟨1,one_pos⟩ (-pole z)
  have h₀ (i : J) : 0 ∉ tsupport ⇑(move Δ ⟨1,one_pos⟩ (-pole z) (f i)) := by
    intro hh
    obtain ⟨x,hx,he⟩ := a.support i hh
    exact pole_avoid hz hn (hs i hx) (sub_eq_zero.mp (by
      simpa only [one_smul,sub_eq_add_neg] using he))
  obtain ⟨u,b⟩ := joint_kelvin hc a.compact h₀
  let c := joint_move hc b.compact ⟨modulus z,modulus_pos z⟩ (pole z)
  have p := joint_comp a b (fun _ _ => one_pos) (fun _ hx => factorAt_pos hx)
  have t := joint_comp p c (fun _ hx => mul_pos (factorAt_pos hx.2) one_pos)
    (fun _ _ => modulus_pos z)
  refine ⟨_,t.restrict ?_ hs ?_ ?_⟩
  · intro x hx
    refine ⟨⟨Set.mem_univ _,?_⟩,Set.mem_univ _⟩
    change (1:ℝ) • x + -pole z ≠ 0
    rw [one_smul,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (pole_avoid hz hn hx)
  · intro x hx
    simpa only [Function.comp_apply,one_smul,sub_eq_add_neg] using (pole_change hz hn hx).symm
  intro x hx
  simpa only [one_smul,sub_eq_add_neg,mul_one] using quotient_eq hz hn hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
