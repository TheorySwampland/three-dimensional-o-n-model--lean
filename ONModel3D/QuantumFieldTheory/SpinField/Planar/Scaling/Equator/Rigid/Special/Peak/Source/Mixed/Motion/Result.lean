module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Basic
import Mathlib.Tactic.Positivity

/-! Finite covariance for spherical reflections and source charts from the two Ward identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (ht : Tendsto t u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (v : Fin m → Symbol) (d : ℝ)

include ht hν hx

open Equator.Quiet.Sphere (turn)
open QFTInfra.Foundation (radius)
open Motion

theorem acts_turn (hD : ScaleWard A v d) (hK : SpecialWard A v d) (p : Point 2) :
    Acts A d (turn p) (Quiet.Sphere.factor p) v := by
  intro z hz hp
  let y := fun i => z i - p
  let r := 4 + radius p ^ 2
  have hr : 0 < r := by unfold r; positivity
  have hi : Function.Injective y := fun _ _ e => hz (sub_left_inj.mp e)
  have hy : A.H m v y = A.H m v z := by
    simpa only [y,sub_eq_add_neg,add_comm (-p)] using A.translate ht hν hx v hz (-p)
  have hf : Quiet.Sphere.factor p ∘ z = (fun x => r / sqLength x) ∘ y := by
    funext i
    simp only [Function.comp_apply,Quiet.Sphere.factor,← UniqueCFT.radius_sq,y,r]
    rfl
  have hk (i) : 0 < r / sqLength (y i) := by
    rw [← show Quiet.Sphere.factor p (z i) = r / sqLength (y i) from congrFun hf i]
    exact hp i
  let w := fun i => r • UniqueCFT.Kelvin.inv (y i)
  have hw : Function.Injective w :=
    (smul_right_injective (Point 2) hr.ne').comp (UniqueCFT.Kelvin.inv_bijective.1.comp hi)
  have he : turn p ∘ z = fun i => p + w i := funext fun _ => add_comm _ p
  have ha := acts_extend A v d hD UniqueCFT.Kelvin.inv_bijective.1.injOn
    (acts_inversion A ht hν hx v d hK) hr hi hk
  rw [he,A.translate ht hν hx v hw,← hy,ha]
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg (· ^ dimension d (v i)) (congrFun hf.symm i)

theorem acts_mapped (hD : ScaleWard A v d) (hK : SpecialWard A v d)
    (t' : ℝ) {s : ℝ} (hs : 0 < s) (x : Point 2) (u' : ℝ) :
    Acts A d (mapped t' s x u') (multiplier t' s x u') v := by
  let b := (-(u' / 4)) • atPoint s x
  have hg : InjOn (specialMap b) {z | 0 < specialDenom b z} :=
    fun _ h _ h' => UniqueCFT.specialMap_injective h h'
  have he : mapped t' s x u' = fun z => chartScale t' s x • specialMap b z := by
    funext z
    rw [mapped,path_special]
  have hf : multiplier t' s x u' = fun z => chartScale t' s x / specialDenom b z := by
    funext z
    rw [multiplier,denominator_special]
  rw [he,hf]
  exact fun {z} => acts_extend A v d hD hg (acts_special A ht hν hx v d hK b) (chartScale_pos t' hs x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
