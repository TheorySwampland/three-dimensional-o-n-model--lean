module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

/-! Reflect the grid sample by permuting whole cells. The positive side uses only the original half-space, even after taking any continuous statistic of its readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Reference.Observation (Grid)
open Reference.Reflection (Split)
open Letter.Packet.Field.Plane (above mirrorField)
open Planar.Recovery.Strong.Magnetic (info)
open scoped ComplexConjugate

variable {n : ℕ} {I : Type} [Fintype I] {G : Grid n I} {a : Fin n → I → ℝ}

/-- The output coordinates of each negative cell are listed in the reflected frame. -/
structure Layout (G : Grid n I) (a : Fin n → I → ℝ) where
  side : Finset (Fin n)
  pair : Equiv.Perm (Fin n)
  square : Function.Involutive pair
  covers : side.image pair = sideᶜ
  weight : ∀ i, a (pair i) = a i
  near : ∀ i ∈ side, ∀ j, Measurable[info above] (G.read i j)
  moves : ∀ i j ω, G.read i j (mirrorField ω) = G.read (pair i) j ω

namespace Layout

variable (d : Layout G a)

def flip (x : G.Box) : G.Box := fun i => x (d.pair i)

def agree (x y : G.Box) : Prop := ∀ i ∈ d.side, x i = y i

omit [Fintype I] in
theorem twice : Function.Involutive d.flip := fun _ => funext fun i => by
  simp only [flip,d.square i]

omit [Fintype I] in
theorem flipped (ω : Field 2) : G.sample (mirrorField ω) = d.flip (G.sample ω) :=
  funext fun i => funext fun j => Subtype.ext (d.moves i j ω)

theorem adapted {Y : G.Box → ℂ} (hy : Continuous Y)
    (hl : ∀ x y, d.agree x y → Y x = Y y) : Measurable[info above] (Y ∘ G.sample) := by
  let _ : MeasurableSpace (Field 2) := info above
  let W : Field 2 → G.Box := fun ω i => if i ∈ d.side then G.sample ω i else G.sample 0 i
  have hw : Measurable W := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ d.side
    · simp only [W,ite_eq_left hi]
      exact Measurable.of_eval fun j => (d.near i hi j).subtype_mk
    simp only [W,ite_eq_right hi]
    exact measurable_const
  have he : Y ∘ G.sample = Y ∘ W := funext fun ω => hl _ _ (fun i hi => by
    simp only [W,ite_eq_left hi])
  rw [he]
  exact hy.measurable.comp hw

def split (h : Base Q) (L : Fin n → I → Field 2)
    (hs : ∀ i, G.size (a i) ≤ 1/2) : Split (G.tilt Q a L hs) where
  flip := d.flip
  agree := d.agree
  side := d.side
  pair := d.pair
  image := d.covers
  weight i _ x := by
    change Fin n at i
    change G.weight a i (d.flip x) = G.weight a (d.pair i) x
    unfold Grid.weight
    rw [d.weight]
    rfl
  local_weight i hi x y he := by
    change Fin n at i
    change G.weight a i x = G.weight a i y
    simp only [Grid.weight,Grid.apply,he i hi]
  base Y hy hl := by
    change (∫ x, conj (Y (d.flip x)) * Y x ∂(Q.map G.sample).toMeasure) ∈ _
    have hf : Continuous d.flip := continuous_pi fun _ => continuous_apply _
    have hc : Continuous (fun x => conj (Y (d.flip x)) * Y x) :=
      (Complex.continuous_conj.comp (hy.comp hf)).mul hy
    rw [ProbabilityMeasure.toMeasure_map,integral_map G.continuous_sample.measurable.aemeasurable
      hc.aestronglyMeasurable]
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hy.continuousOn
    have hp := h _ (d.adapted hy hl) ⟨C,fun _ => hC _ (Set.mem_univ _)⟩
    simpa only [Function.comp_apply,d.flipped] using hp

end Layout

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
