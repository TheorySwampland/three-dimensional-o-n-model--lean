module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Agreement

/-! Transport finite magnetic words into a common chart. The two projected copies are evaluated against the very same linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Atlas (north north_norm openDomain)
open Mixed (leg lift lift_token)
open Mixed.Magnetic (Valid allowed allow_prod)
open Lens (pole)

variable {κ ι : Type} [Fintype ι] {F : Frame κ} {c : Point 2} {r : ℝ}
    {x y : ι → Leg} (v : Lens.View F c r) {z w : Atlas.Space}

def product (x : ι → Leg) := ∏ i, token ℝ (x i)

def move (v : Lens.View F c r) := (affine ℝ v.pose).comp (lift ℝ north v.axis)

def into (v : Lens.View F c r) (z : Atlas.Space) (b : Bool) :=
  (lift ℝ (pole b) z).comp (move v)

theorem move_product (x : ι → Leg) : move v (product x) = product (side v ∘ x) := by
  simp only [move,product,AlgHom.comp_apply,map_prod,lift_token,affine_token,side,Function.comp_def]

theorem into_product (z : Atlas.Space) (b : Bool) (x : ι → Leg) :
    into v z b (product x) = product (leg (pole b) z ∘ side v ∘ x) := by
  rw [into,AlgHom.comp_apply,move_product]
  simp only [product,map_prod,lift_token,Function.comp_def]

theorem reflected_product (z : Atlas.Space)
    (hx : ∀ i, (x i).1 ≠ c) (ha : ∀ i, (x i).1 ≠ v.pole)
    (hb : ∀ i, (y i).1 ≠ v.pole) (he : ∀ i, Reflected c r (x i) (y i)) :
    into v z true (product y) = into v z false (product x) := by
  rw [into_product,into_product]
  exact congrArg product (funext fun i => common v z (hx i) (ha i) (hb i) (he i))

theorem token_allowed {u : Leg} (hu : u.1 ∈ openDomain z w) :
    token ℝ u ∈ allowed ℝ z w := by
  let a : Network.Flow.Family := ⟨1,fun _ => .inl u⟩
  have h : Valid z w a := fun _ => hu
  have he : word ℝ a = token ℝ u := by
    change (∏ _ : Fin 1, token ℝ u) = _
    simp
  rw [← he]
  exact h.word

theorem native (ha : ∀ i, (x i).1 ≠ v.pole) : product x ∈ allowed ℝ north v.axis := by
  refine allow_prod fun i _ => token_allowed ?_
  intro he
  rw [Lens.View.axis,neg_neg] at he
  exact ha i (Atlas.chart_inj _ he)

theorem moved (h : ∀ i, (side v (x i)).1 ∈ openDomain north z) :
    move v (product x) ∈ allowed ℝ north z := by
  rw [move_product]
  exact allow_prod fun i _ => token_allowed (h i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
