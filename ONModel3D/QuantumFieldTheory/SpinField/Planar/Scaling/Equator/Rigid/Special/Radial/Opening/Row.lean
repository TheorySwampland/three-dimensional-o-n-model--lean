module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening.Track
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Translate
import Mathlib.Tactic.Linarith

/-! The matrix between the two physical cuts is the translate
of the operator of the centered, turned table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole family count)
open Axis.Purity.Insert (Grid Location lift sandwich transport_pair Tame physicalLimit limit_inner)
open Axis.Purity.Insert.Rotation (turned)
open Planar.Recovery.Plane.Cone (spatial_norm)
open Planar.Recovery.Plane.Cone.Position (offset transport transport_inner transport_neg)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin
open Stiffness.Markov (reindex)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {a b ρ M : ℝ} {q : ℕ → ℕ} {y : Location} {Z : Table}

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "J" => toWhole hν hW g.tends

def sampleAt (y : Location) (Z : Table) (i : ℕ) := g.read g.cell (Table.place y Z) i

def rotatedAt (q : ℕ → ℕ) (y : Location) (Z : Table) (i : ℕ) :=
  sampleAt g y Z i ∘ reindex (Outside.turn (q i))

theorem bounded (q : ℕ → ℕ) (y : Location) (Z : Table) (i : ℕ) :
    IsBoundedObservable (rotatedAt g q y Z i) := by
  have h := g.bounded g.cell (Table.place y Z) i
  obtain ⟨C,hC⟩ := h.2
  exact ⟨h.1.comp (Outside.turn_embedding _).measurable,C,fun _ => hC _⟩

def row (q : ℕ → ℕ) (y : Location) (Z : Table) (a b : ℝ) (i : ℕ) :=
  sandwich hν (bounded g q y Z i) (span t a i) (span t b i)

theorem row_bound (q : ℕ → ℕ) (y : Location) (Z : Table) (a b : ℝ) (i : ℕ) :
    ‖row g q y Z a b i‖ ≤ ‖g.row (sites g q y) (turned Z) a b i‖ := by
  let d := offset t (lateral y) i
  let P := g.row (sites g q y) (turned Z) a b i
  have h (x : Whole ν) : transport hν d (transport hν (-d) x) = x :=
    DFunLike.congr_fun (transport_neg hν d) x
  have he (x : Whole ν) : row g q y Z a b i x = transport hν d (P (transport hν (-d) x)) := by
    refine ext_inner_left ℂ fun z => ?_
    have hv := transport_pair hν (g.bounded _ _ _) (bounded g q y Z i) d
      (alignment g q y Z i) (span t a i) (span t b i)
      (transport hν (-d) z) (transport hν (-d) x)
    rw [h,h] at hv
    rw [transport_inner hν (-d),neg_neg] at hv
    exact hv
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x => ?_
  rw [he,transport,spatial_norm]
  exact (P.le_opNorm _).trans_eq (by rw [transport,spatial_norm])

theorem tame (hq : At g q (y 2)) (hρ : 0 < ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) :
    Axis.Purity.Insert.Tame U (row g q y Z a b) := by
  obtain ⟨C,hC⟩ := g.tame (follows hq) hρ.le (turned_ball hρ hZ) ha hb
  exact ⟨C,hC.mono fun i hi => (row_bound g q y Z a b i).trans hi⟩

theorem translated (hq : At g q (y 2)) (hρ : 0 < ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) (x w : H) :
    ⟪x,physicalLimit hν hW g.tends (row g q y Z a b) w⟫_ℂ =
      ⟪R (0,-lateral y) x,g.op hW (sites g q y) (turned Z) a b (R (0,-lateral y) w)⟫_ℂ := by
  let z := lateral y
  obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp g.tends) (J (R (0,-z) x))
  obtain ⟨η,hη⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp g.tends) (J (R (0,-z) w))
  have h (v : H) : R (0,z) (R (0,-z) v) = v := by
    have e := DFunLike.congr_fun ((travel_shift (translation hν hW g.tends)).add (0,z) (0,-z)) v
    rw [Prod.mk_add_mk,zero_add,add_neg_cancel,show ((0:ℝ),(0:ℂ)) = 0 from rfl,
      (travel_shift _).zero] at e
    exact e.symm
  have h₁ := g.travel_vector hW z hξ
  have h₂ := g.travel_vector hW z hη
  rw [h] at h₁ h₂
  have h₃ := limit_inner hν hW g.tends (tame g hq hρ hZ ha hb) h₁ h₂
  have h₄ := limit_inner hν hW g.tends
    (g.tame (follows hq) hρ.le (turned_ball hρ hZ) ha hb) hξ hη
  refine tendsto_nhds_unique_of_eventuallyEq h₃ h₄ (.of_forall fun i => ?_)
  exact transport_pair hν (g.bounded _ _ _) (bounded g q y Z i)
    (offset t z i) (alignment g q y Z i) (span t a i) (span t b i) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening
end
