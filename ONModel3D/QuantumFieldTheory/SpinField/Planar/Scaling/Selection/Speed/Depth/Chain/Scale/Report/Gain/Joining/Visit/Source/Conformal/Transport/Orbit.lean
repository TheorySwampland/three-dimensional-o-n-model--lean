module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Joint

/-! Integrate the Ward equation through translated inversions away from the finitely many poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving

open UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (place separation Config)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_sq radius_pos)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius)
open Filter Finset
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E} {K : UniqueCFT.Rigidity.Ward.Kernel ι E V} {x : Config ι} {Y : Velocity}

variable [CompleteSpace E]

def inverted (x : ι → Point 2) : Config ι :=
  fun i => inversion (x i.1) i.2

def heights (x : ι → Point 2) : ι → ℝ := fun i => Real.log (radius (x i)^2)

def translated (x : ι → Point 2) (b : Point 2) : ι → Point 2 := fun i => x i + b

theorem translated_deriv (z : ℝ → ι → Point 2) {b : Point 2} {t : ℝ}
    (hz : ∀ i, HasDerivAt (fun u => z u i) b t) (ht : ∀ i, z t i ≠ 0)
    (h : Joint K (inverted (z t))) (hk : ∀ Y, Holds Y D K (inverted (z t)))
    (v : ι → E) :
    HasDerivAt (fun s => carried D K v (inverted (z s)) (heights (z s))) 0 t := by
  refine motion (z := inverted ∘ z) (u := heights ∘ z) h (hk ⟨0,b⟩) ?_
    (fun i => logarithm (hz i) (ht i)) v
  exact hasDerivAt_pi.mpr fun i =>
    hasDerivAt_pi.mp (position (hz i.1) (ht i.1)) i.2

theorem shift
    (hk : ∀ w : Config ι, Function.Injective (place w) →
      Joint K w ∧ ∀ Y, Holds Y D K w)
    (x : ι → Point 2) (hx : Function.Injective x) (b : Point 2)
    (h₀ : ∀ i, x i ≠ 0) (hb : ∀ i, x i + b ≠ 0) (v : ι → E) :
    carried D K v (inverted (translated x b)) (heights (translated x b)) =
      carried D K v (inverted x) (heights x) := by
  let f := fun u => carried D K v (inverted (translated x u)) (heights (translated x u))
  let S := Set.range (fun i => -x i)
  have hS : S.Finite := Set.finite_range _
  have he (z : ℝ → Point 2) (a : Point 2) (t : ℝ) (hz : HasDerivAt z a t)
      (ht : z t ∉ S) : HasDerivAt (f ∘ z) 0 t := by
    have hi : Function.Injective (place (inverted (translated x (z t)))) :=
      fun _ _ he => hx (add_right_cancel (inv_injective he))
    have hn (i : ι) : x i + z t ≠ 0 :=
      fun h => ht ⟨i,(eq_neg_of_add_eq_zero_right h).symm⟩
    exact translated_deriv (fun s => translated x (z s)) (fun i => hz.const_add (x i))
      hn (hk _ hi).1 (hk _ hi).2 v
  have h₁ : b ∉ S := by
    rintro ⟨i,hi⟩
    exact hb i (by rw [← hi,add_neg_cancel])
  have h₂ : (0 : Point 2) ∉ S := by
    rintro ⟨i,hi⟩
    exact h₀ i (neg_eq_zero.mp hi)
  have h := constant hS f he h₁ h₂
  have hx' : translated x 0 = x := funext fun i => add_zero _
  exact h.trans (by unfold f; rw [hx'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving
end
