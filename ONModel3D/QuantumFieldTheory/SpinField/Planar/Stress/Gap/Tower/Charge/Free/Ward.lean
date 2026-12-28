module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Sum

/-! # Translation and dilation Ward rules in the magnetic chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

open WardFlux (jac)

variable {L R : Module.End ℝ P.carrier}

theorem ActsAtPair.deriv (F : Realization P Δ B) (h : ActsAtPair F.action V L R)
    (l : Fin m → Fin 2) (x y : P.carrier) (ha : Gap.Free.Motion.Admissible p₀ a)
    {b : ℝ → Fin m → Space} {f : Fin m → ℝ → ℝ} {s : ℝ}
    (hb : b s = a) (hf : ∀ i, f i s = ‖a i+p₀‖ ^ (-2*Δ))
    (hpos : ∀ i, HasDerivAt (fun r => point (fromChart p₀ (b r i)))
      (V (point (fromChart p₀ (a i)))) s)
    (hwt : ∀ i, HasDerivAt (f i)
      (‖a i+p₀‖ ^ (-2*Δ) * (Δ/3 * ∑ k, jac V (point (fromChart p₀ (a i))) k k)) s) :
    HasDerivAt (fun r => (∏ i, f i r) *
      correl F.kernel (fun u : P.carrier => F.point u.val) F.spin l x y (fromChart p₀ ∘ b r))
      (-value F l (L x) y a - value F l x (R y) a) s := by
  let k := labels (fun u : P.carrier => F.point u.val) F.spin l x y
  let u := fun r => WithLp.ofLp ∘ (fromChart p₀ ∘ b r)
  have hy : Function.Injective (place (u s)) := by
    unfold u
    rw [hb]
    exact injective_motion ha
  have he := (F.joint.analytic k hy).differentiableAt
  have hu (i) : HasDerivAt (fun r => u r i) ((1:ℝ) • V (u s i)) s := by
    simp only [one_smul, u, Function.comp_apply, hb]
    exact hpos i
  have hw (i) : HasDerivAt (f i) (f i s * ((1:ℝ) * (Δ/3 * ∑ j, jac V (u s i) j j))) s := by
    simp only [one_mul,hf,u,Function.comp_apply,hb]
    exact hwt i
  refine (weighted_deriv he hu hw).congr_deriv ?_
  unfold k
  rw [h.magnetic_sum F l x y hy]
  simp only [value,pull,weights,correl,hf,u,hb,mul_one,mul_sub,mul_neg]

theorem translation_ward (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier)
    (ha : Gap.Free.Motion.Admissible p₀ a) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => value F l x y (translated a (r • basis i)))
      (-value F l (Gap.Free.velocity (physical F.action) i x) y a -
        value F l x (passive F.action i y) a) 0 := by
  refine (translation_acts F.action i).deriv F l x y ha
    (b := fun r : ℝ => translated a (r • basis i))
    (f := fun j r => ‖a j + r • basis i + p₀‖ ^ (-2*Δ)) ?_ ?_ ?_ ?_
  · funext j
    simp [translated]
  · intro j
    simp
  · exact fun j => translation_position (ha.pole j) i
  exact fun j => translation_weight (ha.pole j) i Δ

theorem dilation_ward (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier)
    (ha : Gap.Free.Motion.Admissible p₀ a) :
    HasDerivAt (fun r : ℝ => (r^Δ)^m * value F l x y (r • a))
      (-value F l ((F.action.D + F.action.K 2) x) y a -
        value F l x ((-F.action.D + F.action.K 2) y) a) 1 := by
  have he := (dilation_acts F.action).deriv F l x y ha
    (b := fun r : ℝ => r • a) (f := fun j r => r^Δ * ‖r • a j + p₀‖ ^ (-2*Δ))
    (one_smul ℝ a) (fun _ => by simp) (fun j => dilation_position (ha.pole j))
    (fun j => dilation_weight (ha.pole j) Δ)
  simpa only [value,pull,weights,Pi.smul_apply,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_assoc] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
