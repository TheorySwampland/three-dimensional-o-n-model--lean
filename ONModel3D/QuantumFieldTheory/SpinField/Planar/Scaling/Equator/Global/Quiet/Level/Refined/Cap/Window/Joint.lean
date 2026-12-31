module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Allow nonunit vectors on a restricted mesh. The equality of
the two sums is tested just on the belt algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Admissible)
open Refined.Valuation (observed Grid edge_eq)
open Cap.Local (Prism Four scale ray ray_spec energy_scale four_scale)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {S U : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x y u v Ω : H} {wide : ι → ι → Prop}
    {p : Grid ι} {f g l r : Finset ι → ℝ}

theorem weighted (t : Restricted M (ray Ω x) Ω wide S f)
    (hx : Admissible (M S) x Ω) : Prism M x Ω wide S (scale (‖x‖^2) f) := by
  have h := ray_spec t.base.vacuum.unit x
  have he (U A B : Finset ι) :
      join (join (M U) (M B)) (M A) = M (U ∪ A ∪ B) := by
    rw [← t.base.union,← t.base.union,union_assoc,union_comm B A,← union_assoc]
  constructor
  · intro U A B c
    refine ⟨hx.mono t.base.vacuum.unit ((he U A B).le.trans (t.base.mono c.valid)),?_⟩
    intro hz
    rw [h.given hz,← t.base.union]
    exact (t.reads c).2.1
  intro U A B c
  rw [four_scale,h.cut,(t.reads c).1,Form.conditional,Form.information,
    Read.Mix.direction_unit t.unit,t.unit,one_pow,one_mul,he,← t.base.union,← t.base.union,
    Parity.changeAt,observed,observed]
  simp only [Valuation.four,Parity.cost]
  ring

open Refined.Refinement (Ignores)
variable [TopologicalSpace.SeparableSpace H]

theorem joint (hd : ∀ i, ¬wide i i) (hp : ∀ i j, p.separated i j → wide i j)
    (e : Four (M S) x y u v Ω)
    (a : Restricted M (ray Ω x) Ω wide S f) (ha : Ignores S f)
    (b : Restricted M (ray Ω y) Ω wide S g) (hb : Ignores S g)
    (c : Restricted M (ray Ω u) Ω wide S l) (hc : Ignores S l)
    (d : Restricted M (ray Ω v) Ω wide S r) (ht : Ignores S r) (U : Finset ι) :
    ‖x‖^2 * (Valuation.edge (p.energy f) U / 2) + ‖y‖^2 * (Valuation.edge (p.energy g) U / 2) =
    ‖u‖^2 * (Valuation.edge (p.energy l) U / 2) + ‖v‖^2 * (Valuation.edge (p.energy r) U / 2) := by
  have he (V : Finset ι) :
      ‖x‖^2*p.energy f V + ‖y‖^2*p.energy g V = ‖u‖^2*p.energy l V + ‖v‖^2*p.energy r V := by
    have h := Local.energy a.base hd hp e.1 (weighted a e.2.1) (weighted b e.2.2.1)
      (weighted c e.2.2.2.1) (weighted d e.2.2.2.2) (show V ∩ S ⊆ S from inter_subset_right)
    rw [energy_scale,energy_scale,energy_scale,energy_scale] at h
    unfold scale at h
    rwa [ha.energy p,hb.energy p,hc.energy p,ht.energy p] at h
  simp only [edge_eq]
  linarith only [he U,he Uᶜ,he ∅,he univ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
