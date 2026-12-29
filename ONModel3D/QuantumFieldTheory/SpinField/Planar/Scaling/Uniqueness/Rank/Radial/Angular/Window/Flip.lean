module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip

/-! Simultaneous half-turns of a window preserve the two integration
domains up to their images. The change of variables works for vector
integrals without any additional integrability assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {s : ℝ}

open Thermal.Dose.Leg (half half_apply half_twice)

def turnPair (i : Fin 3) (p : Location) : Location := (half i p.1,half i p.2)

def turnSquare (i : Fin 3) (u : Location × Location) : Location × Location :=
  (turnPair i u.1,turnPair i u.2)

theorem turnPair_twice (i : Fin 3) (p : Location) : turnPair i (turnPair i p) = p := by
  simp only [turnPair,half_twice]

theorem turnSquare_twice (i : Fin 3) (u : Location × Location) :
    turnSquare i (turnSquare i u) = u := by
  simp only [turnSquare,turnPair_twice]

private theorem half_preserving (i : Fin 3) : MeasurePreserving (half i) := by
  let f (k : Fin 3) (t : ℝ) := if k = i then t else -t
  have hf (k : Fin 3) : MeasurePreserving (f k) := by
    by_cases he : k = i
    · rw [show f k = id by funext t; simp [f,he]]
      exact MeasurePreserving.id _
    simpa only [f,ite_eq_right he] using Measure.measurePreserving_neg (volume : Measure ℝ)
  have he : half i = fun x k => f k (x k) := funext fun x => funext fun k => half_apply i x k
  rw [he]
  exact volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
    (f := f) hf

theorem turnPair_preserving (i : Fin 3) : MeasurePreserving (turnPair i) :=
  (half_preserving i).prod (half_preserving i)

theorem turnSquare_preserving (i : Fin 3) : MeasurePreserving (turnSquare i) :=
  (turnPair_preserving i).prod (turnPair_preserving i)

theorem half_continuous (i : Fin 3) : Continuous (half i) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · simp only [half_apply,ite_eq_left hj]
    exact continuous_apply _
  simp only [half_apply,ite_eq_right hj]
  exact (continuous_apply j).neg

theorem turn_apart (i : Fin 3) (u : Location × Location) : Apart (turnSquare i u) ↔ Apart u := by
  have hi : Function.Injective (half i) := (show Function.Involutive (half i) from half_twice i).injective
  simp only [Apart,turnSquare,turnPair,ne_eq,hi.eq_iff]

namespace Window

variable (W : Window s) (i : Fin 3)

def turn : Window s where
  left := half i '' W.left
  right := half i '' W.right
  compact_left := W.compact_left.image (half_continuous i)
  compact_right := W.compact_right.image (half_continuous i)
  valid := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    let P := ((W.valid x hx y hy).slice ![true,false]).turn i
    rw [show ![half i x,half i y] = half i ∘ ![x,y] by funext j; fin_cases j <;> rfl]
    exact ⟨P.good,P.pos,P.small,P.lower,P.upper⟩

theorem turn_site : (W.turn i).site = turnPair i '' W.site :=
  (Set.prodMap_image_prod (half i) (half i) W.left W.right).symm

theorem turn_square : (W.turn i).square = turnSquare i '' W.square := by
  rw [square,turn_site]
  exact (Set.prodMap_image_prod (turnPair i) (turnPair i) W.site W.site).symm

theorem turn_clear : (W.turn i).clear = turnSquare i '' W.clear := by
  rw [clear,turn_square]
  ext u
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,ha⟩
    exact ⟨v,⟨hv,(turn_apart i v).mp ha⟩,rfl⟩
  rintro ⟨v,⟨hv,ha⟩,rfl⟩
  exact ⟨⟨v,hv,rfl⟩,(turn_apart i v).mpr ha⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem turn_integral (F : Location → E) :
    ∫ p in (W.turn i).site, F p = ∫ p in W.site, F (turnPair i p) := by
  rw [turn_site]
  have hi : Function.Involutive (turnPair i) := turnPair_twice i
  have hm := turnPair_preserving i
  exact hm.setIntegral_image_emb (hm.measurable.measurableEmbedding hi.injective) F W.site

theorem square_integral (F : Location × Location → E) :
    ∫ u in (W.turn i).clear, F u = ∫ u in W.clear, F (turnSquare i u) := by
  rw [turn_clear]
  have hi : Function.Involutive (turnSquare i) := turnSquare_twice i
  have hm := turnSquare_preserving i
  exact hm.setIntegral_image_emb (hm.measurable.measurableEmbedding hi.injective) F W.clear

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
