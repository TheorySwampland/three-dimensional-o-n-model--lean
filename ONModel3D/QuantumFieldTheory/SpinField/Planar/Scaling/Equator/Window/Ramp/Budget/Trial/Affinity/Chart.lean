module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Sandwich

/-! # Two sign tables parameterizing a prescribed circle-valued profile -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type}
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

structure Chart (V : Type) where
  fst : V → V
  snd : V → V
  a : V → ℝ
  b : V → ℝ
  table : Assignment V
  real : ∀ r s, XY.re ∘ table r s = labels fst a r
  imag : ∀ r s, XY.im ∘ table r s = labels snd b s

namespace Chart

def supported (P : Chart V) (S : Finset V) : Prop :=
  (∀ k ∈ S, P.fst k ∈ S) ∧ ∀ k ∈ S, P.snd k ∈ S

def normal (i : V) (f : V → V) (a : V → Circle) : Chart V where
  fst := fun _ => i
  snd := f
  a := XY.re ∘ a
  b := fun k => |XY.im (a k)|
  table := axial i f a
  real r s := funext (axial_re i f a r s)
  imag r s := funext (axial_im i f a r s)

def crossed (j : V) (g : V → V) (b : V → Circle) : Chart V where
  fst := g
  snd := fun _ => j
  a := fun k => |XY.im (b k)|
  b := fun k => -XY.re (b k)
  table := fun r s => twirl (axial j g b s r)
  real r s := funext fun k => (twirl_re _ k).trans (axial_im j g b s r k)
  imag r s := funext fun k => (twirl_im _ k).trans (by rw [axial_re,labels,neg_mul])

theorem normal_supported (hi : i ∈ S) (hf : ∀ k ∈ S, f k ∈ S) (a : V → Circle) :
    (normal i f a).supported S := ⟨fun _ _ => hi,hf⟩

theorem crossed_supported (hi : i ∈ S) (hf : ∀ k ∈ S, f k ∈ S) (a : V → Circle) :
    (crossed i f a).supported S := ⟨hf,fun _ _ => hi⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
