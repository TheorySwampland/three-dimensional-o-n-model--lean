module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Ladder
import Mathlib.Tactic.Ring

/-! For every nonzero vector the conditional information in its
domain is read on its normalized representative. At zero the
information test is vacuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Admissible)
open Refined.Valuation (observed Grid four)
open Refined.Parity (Tested)
open Belt (Paid)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S X Y : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x y Ω : H} {wide : ι → ι → Prop}
    {P Q R : VonNeumannAlgebra H} {f : Finset ι → ℝ}

open scoped Classical

def ray (Ω x : H) := if x = 0 then Ω else Read.Mix.direction x

omit [CompleteSpace H] in
theorem ray_spec (hΩ : ‖Ω‖ = 1) (x : H) : UnitRay x (ray Ω x) := by
  by_cases hx : x = 0
  · exact ⟨by simpa [ray,hx] using hΩ,fun hh => (hh hx).elim⟩
  exact ⟨by simpa [ray,hx] using Read.Mix.norm_direction hx,fun _ => by simp [ray,hx]⟩

omit [CompleteSpace H] in
theorem ray_unit (hx : ‖x‖ = 1) (Ω : H) : ray Ω x = x := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  simp [ray,hn,Read.Mix.direction_unit hx]

theorem UnitRay.prism (h : UnitRay x y) (t : Tested M y Ω wide f)
    (hx : Admissible (M S) x Ω) : Prism M x Ω wide S (scale (‖x‖^2) f) := by
  have he (U A B : Finset ι) :
      join (join (M U) (M B)) (M A) = M (U ∪ A ∪ B) := by
    rw [← t.base.union,← t.base.union,union_assoc,union_comm B A,← union_assoc]
  constructor
  · intro U A B c
    have hh := (t.reads (U := U) (A := A) (B := B) ⟨trivial,c.left,c.right,c.apart⟩).2.1
    refine ⟨hx.mono t.base.vacuum.unit ((he U A B).le.trans (t.base.mono c.valid)),?_⟩
    intro hz
    rw [h.given hz,← t.base.union]
    exact hh
  intro U A B c
  have hh := (t.reads (U := U) (A := A) (B := B) ⟨trivial,c.left,c.right,c.apart⟩).1
  rw [four_scale,h.cut,hh,Form.conditional,Form.information,Read.Mix.direction_unit t.unit,t.unit,
    one_pow,one_mul,he,← t.base.union,← t.base.union,Parity.changeAt,observed,observed]
  simp only [four,Parity.cost]
  ring

theorem UnitRay.input (h : UnitRay x y) (m : Setting M X Y P Q R Ω)
    (t : Tested M y Ω wide f) (hp : Paid y P Q R) (a : Admissible R x Ω) :
    Input M X Y P Q R x Ω wide (scale (‖x‖^2) f) :=
  ⟨ready m.ladder.last m.base.vacuum.unit (fun hx => by rw [h.given hx]; exact hp) a,
    h.prism t (a.mono m.base.vacuum.unit m.strip)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
