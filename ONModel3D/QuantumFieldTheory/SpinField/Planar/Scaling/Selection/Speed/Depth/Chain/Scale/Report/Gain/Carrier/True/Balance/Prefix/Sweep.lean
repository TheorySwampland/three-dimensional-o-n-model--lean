module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Folio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! The scheduled increment is linear and commutes with the outer prediction. It transports any family of local tests to a translated subpanel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open StatisticalMechanics (mem_move)
open scoped Classical

variable {X W F C I : Type} {V U : Finset Site} {μ : Schedule} {v z : Site}
    {N n k i : ℕ} {P : Precision}

def Schedule.sweep (μ : Schedule) (V : Finset Site) (v : Site) :
    (Finset Site → X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := μ.change V v (fun S => f S x)
  map_add' f g := funext fun x => μ.change_add V v (fun S => f S x) (fun S => g S x)
  map_smul' c f := by
    funext x
    simp only [Schedule.change,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sub]
    exact map_smul (μ.mean V v) c (fun S => f S x - f (insert v S) x)

theorem Schedule.sweep_apply (μ : Schedule) (v : Site) (f : Finset Site → X → ℝ) (x : X) :
    μ.sweep V v f x = μ.mean V v (fun S => f S x - f (insert v S) x) := rfl

theorem Schedule.sweep_expect [Fintype X] (μ : Schedule) (hv : v ∈ V) (p : Law X)
    (u : X → I) (f : Finset Site → X → ℝ) :
    expect p u (μ.sweep V v f) = μ.sweep V v (fun S => expect p u (f S)) := by
  funext x
  refine (μ.expectation hv p u (fun S t => f S t - f (insert v S) t) x).trans ?_
  simp only [expect_sub,Schedule.sweep_apply]

theorem Schedule.sweep_small [Fintype X] (μ : Schedule) (hv : v ∈ V) {p : Law X}
    {f : Finset Site → X → ℝ}
    (h : ∀ S, Moment p k (P.err i) (fun x => f S x - f (insert v S) x)) :
    Moment p k (P.err i) (μ.sweep V v f) :=
  μ.moment hv (P.err_nonneg _) (fun S x => f S x - f (insert v S) x) (fun S _ => h S)

theorem Schedule.sweep_close [Fintype X] (μ : Schedule) (hv : v ∈ V) {p : Law X}
    (hk : 0 < k) {f g : Finset Site → X → ℝ}
    (h : ∀ S, Moment p k (P.err i) (fun x => f S x - g S x)) :
    Moment p k (P.err (i+1)) (fun x => μ.sweep V v f x - μ.sweep V v g x) := by
  change Moment _ _ _ (μ.sweep V v f - μ.sweep V v g)
  rw [← map_sub]
  refine μ.sweep_small hv fun S =>
    ((h S).diff (h (insert v S)) hk).relax (by omega)

def backset (z : Site) (U S : Finset Site) :=
  StatisticalMechanics.move (-z) (S ∩ StatisticalMechanics.move z U)

theorem backset_member (hv : v ∈ U) (z : Site) (S : Finset Site) :
    z+v ∈ S ↔ v ∈ backset z U S := by
  have h₁ : z+v ∈ StatisticalMechanics.move z U ↔ v ∈ U := mem_move z v
  have h₂ : -z+(z+v) ∈ StatisticalMechanics.move (-z) (S ∩ StatisticalMechanics.move z U) ↔
      z+v ∈ S ∩ StatisticalMechanics.move z U := mem_move (-z) (z+v)
  rw [neg_add_cancel_left] at h₂
  rw [backset,h₂,mem_inter]
  exact (and_iff_left (h₁.mpr hv)).symm

theorem Schedule.sweep_back (μ : Schedule) (hw : StatisticalMechanics.move z U ⊆ V)
    (hz : z ∈ StatisticalMechanics.move z U) (h₀ : 0 ∈ U) (f : Finset Site → X → ℝ) :
    μ.sweep V z (fun S => f (backset z U S)) = μ.sweep U 0 f := by
  funext x
  let g := fun S => f (StatisticalMechanics.move (-z) S) x
  have ht := μ.translate_change (R := g) (T := fun S => f S x) h₀ z
    (fun S => congrArg (fun T => f T x) (move_back z S))
  rw [add_zero] at ht
  change _ = μ.change U 0 (fun S => f S x)
  rw [Schedule.sweep_apply,← ht,Schedule.change,← μ.restrict hz hw]
  refine congrArg (μ.mean V z) (funext fun S => ?_)
  have he : insert z S ∩ StatisticalMechanics.move z U =
      insert z (S ∩ StatisticalMechanics.move z U) := by
    ext i
    by_cases hi : i = z <;> simp [hi,hz]
  rw [show backset z U (insert z S) =
      StatisticalMechanics.move (-z) (insert z (S ∩ StatisticalMechanics.move z U)) from
        congrArg (StatisticalMechanics.move (-z)) he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
