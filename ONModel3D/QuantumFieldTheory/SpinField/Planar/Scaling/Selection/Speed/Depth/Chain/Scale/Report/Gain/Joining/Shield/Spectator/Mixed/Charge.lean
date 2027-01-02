module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Cell
import Mathlib.Tactic.Ring

/-! Compute the mixed lattice average after updating the separated sites. The retained local multiplier is only used on its given domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

open Stress.Fixed.Construction (dist_position_le)
open Letter.Period.Magnetic.Packing (distance nearest_le nearest_le_one nearest_link)
open Collision (cell rounded_dist)
variable {x : Config 2 n} {e : ℝ}

open Network.Eliminate.Origin.Cap.Traction.Window (wordAt)
variable {hν : IsFreeBoundaryState betaChi ν} {U : Set (Point 2)} {X Z : Observable}
    {M K : ℝ} {l : Fin n → Fin 2}

def Away (e : ℝ) (U O : Set (Point 2)) :=
  ∀ y ∈ O, ∀ z ∈ U, e < dist z y

theorem Away.disjoint (h : Away e U O) (he : 0 ≤ e) : Disjoint U O :=
  Set.disjoint_left.mpr fun x hx hy => (h x hy x hx).not_ge ((dist_self _).le.trans he)

theorem uncharged (hν : IsFreeBoundaryState betaChi ν)
    (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O) (hx : Function.Injective x)
    (hsite : ∀ i, position a (Collision.cell a (x i)) ∈ O)
    (hZ : IsBoundedObservable Z) (hd : DependsOn Z (position a ⁻¹' U))
    (l : Fin n → Fin 2) :
    wordAt hν a Z l (Collision.cell a ∘ x) =
      ∫ σ, Z σ * ∏ i, (axialUnit hν a).val *
        shade (radiusAt a e x i) (Collision.cell a (x i)) (l i) σ ∂ν.toMeasure := by
  have hu := update hν (r := radiusAt a e x) (x := Collision.cell a ∘ x) (distant a he he' hx)
    l Finset.univ hZ (by
      intro i _ _ σ η
      apply hd
      intro z hz
      exact dite_eq_right (show z ∉ hole (radiusAt a e x i) (Collision.cell a (x i)) from fun hi =>
        (ho _ (hsite i) _ hz).not_ge ((within a he hx i (hole_subset _ _ hi)).trans
          (mul_le_of_le_one_right he.le (nearest_step i)))))
  have hh := congrArg ((axialUnit hν a).val^n * ·) hu.symm
  rw [← integral_const_mul,← integral_const_mul] at hh
  unfold wordAt
  refine Eq.trans ?_ (hh.trans ?_) <;> refine integral_congr_ae (.of_forall fun σ => ?_)
  · simp only [Function.comp_apply,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    ring
  simp only [Function.comp_apply,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  ring

theorem replace_word (hν : IsFreeBoundaryState betaChi ν)
    (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O) (hx : Function.Injective x)
    (hsite : ∀ i, position a (Collision.cell a (x i)) ∈ O)
    (h : Exchange ν (position a ⁻¹' U) X Z) (l : Fin n → Fin 2) :
    wordAt hν a X l (Collision.cell a ∘ x) =
      ∫ σ, Z σ * ∏ i, (axialUnit hν a).val *
        shade (radiusAt a e x i) (Collision.cell a (x i)) (l i) σ ∂ν.toMeasure := by
  refine Eq.trans ?_ (uncharged hν he he' ho hx hsite h.right h.image l)
  refine h.equal _ (spinWord_bounded (axialUnit hν) a l (Collision.cell a ∘ x)) ?_
  intro σ τ hστ
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : Collision.cell a (x i) ∈ (position a ⁻¹' U)ᶜ :=
    fun hi => Set.disjoint_left.mp (ho.disjoint he.le) hi (hsite i)
  exact congrArg (fun y : Spin 2 => (axialUnit hν a).val * y.val (l i)) (hστ _ hne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
