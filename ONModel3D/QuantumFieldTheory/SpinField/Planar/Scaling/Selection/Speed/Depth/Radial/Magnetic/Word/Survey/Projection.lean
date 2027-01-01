module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Outcome
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Distance

/-! Remove the raw mark from its private probability space using
its one-leg projection. The complete law and every single marginal
come from the very same physical draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

variable {Ω : Type} [MeasurableSpace Ω] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

open UniqueCFT.Report (Reads)

theorem marker_split (i : Index w)
    (hi : (w.get i).1 ∉ inputs K (Y (w.get i)).2 (Y (w.get i)).1)
    (z : Output Y w A i) (x : Ω) :
    observe U V (fun y => singleDraw K Y w i z y * marker K Y m w i y) x =
      observe U V (singleDraw K Y w i z) x * observe U V (marker K Y m w i) x := by
  let I : ↥V := ⟨(w.get i).1,included K Y w i (by simp [support])⟩
  have h₁ : Reads ({I}ᶜ) (singleDraw K Y w i z) := by
    intro y t h
    unfold singleDraw draw
    congr 2
    funext j
    apply h
    apply mem_compl.mpr
    rw [mem_singleton]
    intro he
    have h' : j.val = (w.get i).1 := congrArg Subtype.val he
    exact hi (h' ▸ j.property)
  have h₂ : Reads {I} (marker K Y m w i) := by
    intro y t h
    exact congrArg (m (w.get i).2.2) (h I (mem_singleton_self _))
  exact Law.array_disjoint h₁ h₂ disjoint_compl_left (fun j : ↥V => U.read x j.val)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local.Digit.Hole (ancestor)

theorem avoids {n : ℕ} {K : Channel (width n) A} (hc : Meet.Mixing.Interior K)
    (g H : ℕ) (a : Signal.Mark) :
    a.1 ∉ inputs K (shell n g H a).2 (shell n g H a).1 := by
  intro h
  have hh := inputs_ancestor hc h
  obtain ⟨v,hv,he⟩ := mem_image.mp hh
  have hz : v = 0 := add_left_cancel (he.trans (add_zero _).symm)
  rw [hz] at hv
  exact (mem_sdiff.mp hv).2 (Critical.mem_box_norm.mpr (by simp))

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem project {d : ℝ} {f : Index w → Ω → ℝ} {u : Index w → ℝ}
    (hd : 0 < d) (hi : ∀ i : Index w, (w.get i).1 ∉ inputs K (Y (w.get i)).2 (Y (w.get i)).1)
    (hp : ∀ i, mean (U.draw μ) V (reference K Y m w i) = d^2 * u i)
    (hf : ∀ i, Integrable (f i) μ.toMeasure)
    (he : ∀ i z, (∫ x, observe U V (singleDraw K Y w i z) x *
      observe U V (marker K Y m w i) x ∂μ.toMeasure) =
      d * (∫ x, observe U V (singleDraw K Y w i z) x * f i x ∂μ.toMeasure)) :
    Fibers K Y m w (U.draw μ) (outcome K Y w U μ) Prod.snd (fun i y => f i y.1) u d := by
  refine ⟨hd,fun v => measurable_snd (measurableSet_singleton v),outcome_full K Y w U μ,
    hp,outcome_mass K Y w U μ,?_⟩
  intro i z
  rw [outcome_single K Y w U μ i z (hf i),← he,← Meet.Mixing.Private.integral]
  exact integral_congr_ae (.of_forall (marker_split K Y m w U i (hi i) z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
