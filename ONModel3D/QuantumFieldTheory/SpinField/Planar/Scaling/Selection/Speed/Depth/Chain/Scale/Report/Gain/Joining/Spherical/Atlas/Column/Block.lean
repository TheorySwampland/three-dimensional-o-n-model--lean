module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! For one magnetic leg per box the local units cancel exactly.
The measured graph reads the ordinary unscaled radial tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)


open Initial.Window (stack_plain)

variable (B : Tray X n) (a : Fin n → Fin 2)

def group (Y : Fin n → W) :=
  (∏ i, (X.F.ends.unit.val / (B.scale i).val)^Δ) •
    B.product η X.h.fit.one X.h.upper Y

def atoms (y : Fin n → Points 1) :=
  B.assemble (fun i => t.layout.diagram (fun _ => a i) (y i))

theorem plain {y : Fin n → Points 1} (hy : ∀ i, Good t.q (y i)) :
    Flow.Plain (atoms X t B a y).val := by
  apply stack_plain
  intro i
  rw [Letter.Period.Magnetic.Placement.Layout.families,t.layout.diagram_val _ (hy i)]
  exact fun _ => rfl

set_option maxHeartbeats 600000 in
theorem expand {y : Fin n → Points 1} (hy : ∀ i, Good t.q (y i)) :
    allLegs (fieldAt Δ) (atoms X t B a y).val =
      ∏ i, (((B.scale i).val * (t.layout.unitAt (y i) 0).val)^Δ) •
        (MvPolynomial.X (a i,location X B y i) : Mobius.Table) := by
  rw [atoms,Letter.Period.Magnetic.Placement.Layout.assemble,Menu.legs]
  refine prod_congr rfl fun i _ => ?_
  rw [Letter.Period.Magnetic.Placement.Layout.families,t.layout.diagram_val _ (hy i)]
  unfold allLegs
  let _ : Unique (Fin (Letter.Period.Magnetic.Placement.place (B.center i) (B.scale i)
      (t.layout.family (fun _ => a i) (y i))).1) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.prod_unique]
  rfl

theorem evaluation {y : Fin n → Points 1} (hy : ∀ i, Good t.q (y i))
    (hx : regular X (location X B y)) :
    X.m.Q (group X B (fun i => t.seed (a i) (y i))) = vector X a (location X B y) := by
  let d := fun i => (t.layout.unitAt (y i) 0).val
  let z := atoms X t B a y
  have hp := plain X t B a hy
  have hc : Flow.count z.val.2 = 0 := sum_eq_zero fun i _ => hp i
  have he : Graph.Related K Δ X.k X.m.a η (fun _ => True)
      (point η z) (allLegs (fieldAt Δ) z.val) := by
    rw [← Calibration.High.atom_unmarked X.m.a η z hc,← Graph.plain X.h.fit z.property.1 hp]
    exact .atom _ trivial
  let c := fun i => (X.F.ends.unit.val / (B.scale i).val)^Δ
  have ht : (∏ i, c i) • (∏ i, d i ^ (-Δ)) • allLegs (fieldAt Δ) z.val =
      (object a (location X B y)).product Δ X.F.ends.unit := by
    rw [expand X t B a hy,← Finset.prod_smul,← Finset.prod_smul,Flow.Pattern.product]
    refine prod_congr rfl fun i _ => ?_
    have hi : 0 < (B.scale i).val := (B.scale i).property
    have hd : 0 < d i := (t.layout.unitAt (y i) 0).property
    rw [smul_smul,smul_smul]
    unfold c
    rw [Real.div_rpow X.F.ends.unit.property.le hi.le,Real.rpow_neg hd.le,
      Real.mul_rpow hi.le hd.le]
    unfold fieldAt
    congr 1
    have h₁ := Real.rpow_pos_of_pos hi Δ
    have h₂ := Real.rpow_pos_of_pos hd Δ
    unfold d at *
    field_simp
  refine (model X).evaluate (S := fun _ => True) ?_ (.inside (product_limit X a _ hx).clean)
  rw [← ht,group]
  unfold Kit.seed
  rw [(B.product η X.h.fit.one X.h.upper).map_smul_univ (fun i => d i ^ (-Δ))
    (fun i => point η (t.layout.diagram (fun _ => a i) (y i))),B.product_point]
  exact .smul _ (.smul _ he)

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
