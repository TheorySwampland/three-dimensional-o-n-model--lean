module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Endpoint
public import NonzeroQFT.AngularLinkOperatorReal

/-! The three delayed links act on the single labelled reflection
space. Their real boundary translates the word, with negative
reflection of the displacement for the adjoint first link. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open NonzeroQFT Set
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateTubeMargin AngularOrderedSplit
    angularLinkPoint angularLinkPoint_ofReal angularLinkDelay angularLinkDelay_le
    angularTubeDelay_margin_pos_of_height differentiable_angularLinkPoint)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i j : Fin 3} {k l : ℕ}
  (h : Reflected M (coordinateFieldMirror i))

theorem physical_translate (hr : JointMirrors M) (d : Point 2) (hd : 0 ≤ d i) :
    physical h (fun a => (d a : ℂ)) = h.translate (displacement (axis_forward i) d hd) := by
  rw [physical_real h hr d hd,realOrbit,orbit]
  apply congrArg h.translate
  apply Subtype.ext
  rw [orbitOffset_val i (NNReal.coe_nonneg _)]
  exact coordinatePacketTransverse_physicalRealTranslation i d hd

theorem physical_adjoint (hr : JointMirrors M) (d : Point 2) (hd : 0 ≤ d i)
    (hd' : 0 ≤ (-(coordinateFieldMirror i).reflect d) i) :
    (physical h (fun a => (d a : ℂ))).adjoint =
      physical h (fun a => ((-(coordinateFieldMirror i).reflect d) a : ℂ)) := by
  rw [physical_translate h hr _ hd,physical_translate h hr _ hd',
    ← ContinuousLinearMap.star_eq_adjoint,h.translate_star]
  rfl

def link (j : Fin 3) (D : AngularOrderedSplit k) (t : ℝ) (a : Fin 3) (z : ℂ) :=
  tube h (angularLinkPoint i j (D.link a) (angularLinkDelay t a) z)

theorem link_bound (hr : JointMirrors M) (j : Fin 3) (D : AngularOrderedSplit k)
    (t : ℝ) (a : Fin 3) (z : ℂ) : ‖link h j D t a z‖ ≤ 1 := tube_contracts h hr _

theorem link_diff (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin 3) (z : ℂ)
    {γ B t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (hgap : γ ≤ D.linkAt i j z.re a i) (hb : |z.im| ≤ B)
    (htb : t ≤ γ/2 * Real.exp (-B)) : DifferentiableAt ℂ (link h j D t a) z := by
  have hm : 0 < coordinateTubeMargin 0 (angularLinkPoint i j (D.link a) (angularLinkDelay t a) z) := by
    have hh := angularTubeDelay_margin_pos_of_height hij (D.link a) z.re z.im
      (angularLinkDelay t a) hγ hgap hb ((angularLinkDelay_le ht a).trans htb)
    rw [Complex.re_add_im] at hh
    exact hh
  have ho : IsOpen {x | 0 < coordinateTubeMargin 0 x} :=
    isOpen_lt continuous_const continuous_spectralTubeMargin
  exact ((tube_diff h).differentiableAt (ho.mem_nhds hm)).comp z
    (differentiable_angularLinkPoint i j _ _ z)

theorem link_real (hij : i ≠ j) (D : AngularOrderedSplit k) (t : ℝ) (a : Fin 3) (α : ℝ) :
    link h j D t a α = physical h (fun b => (D.realLink i j α t a b : ℂ)) := by
  rw [link,angularLinkPoint_ofReal hij]
  rfl

variable {h}

theorem PointFamily.move (V : PointFamily h K) (hr : JointMirrors M) (d : Point 2)
    (hd : 0 ≤ d i) (a : Fin l → Fin N) {x : Config 2 l} (hx : Positive i x) :
    physical h (fun b => (d b : ℂ)) (V.vector l a x) = V.vector l a (fun b => x b + d) := by
  rw [physical_real h hr _ hd,realOrbit,V.translate a hx _ (NNReal.coe_nonneg _)]
  simp only [axis,coordinatePacketTransverse_physicalRealTranslation]

theorem PointFamily.left_link (V : PointFamily h K) (hr : JointMirrors M)
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin k → Fin N) {α t : ℝ}
    (hp : Positive i (D.leftAt i j α)) (hgap : angularLinkDelay t 0 ≤ D.linkAt i j α 0 i) :
    (link h j D t 0 α).adjoint (V.vector k a (D.leftAt i j α)) =
      V.vector k a (D.linkedLeft i j α t) := by
  have hd := D.realLink_time_nonneg i j α t 0 hgap
  have hd' := D.realLink_adjoint_time_nonneg i j α t 0 hgap
  rw [link_real h hij,physical_adjoint h hr _ hd hd',V.move hr _ hd' a hp]
  rfl

theorem PointFamily.right_link (V : PointFamily h K) (hr : JointMirrors M)
    (hij : i ≠ j) (D : AngularOrderedSplit k) (a : Fin k → Fin N) {α t : ℝ}
    (hp : Positive i (D.rightAt i j α)) (hgap : angularLinkDelay t 2 ≤ D.linkAt i j α 2 i) :
    link h j D t 2 α (V.vector k a (D.rightAt i j α)) =
      V.vector k a (D.linkedRight i j α t) := by
  rw [link_real h hij,V.move hr _ (D.realLink_time_nonneg i j α t 2 hgap) a hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
