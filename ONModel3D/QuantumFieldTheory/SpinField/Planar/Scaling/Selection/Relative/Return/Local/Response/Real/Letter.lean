module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Kernel

/-! Taking the residue of a stationary joint reading gives the actual
letter integral of the constant coefficients, with every shift retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest average)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Module MvPowerSeries Finset Filter MeasureTheory
open LocalTest (regular blend)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

variable (F : Fin q → regular v.fixed) (x : Fin q → Site)

def letterIntegral (v : Model Q Δ m A) (F : Fin q → regular v.fixed) (x : Fin q → Site) : ℝ :=
  ∫ ω, ∏ i, (shiftMap v.fixed v.homogeneous (x i) (F i)).val ω ∂v.q.toMeasure

private theorem grouped_ae (s : Setup v r) (f : Fin q → Test) (J : List (Fin q)) :
    ⇑(term 0 (Product.groupedSeries s J f x)).val =ᵐ[v.q.toMeasure]
      (fun ω => (J.map fun i => (S (x i) (term 0 (f i))).val ω).prod) := by
  induction J with
  | nil =>
    rw [Product.groupedSeries,List.map_nil,Product.combine_nil,initial]
    exact oneTest_ae v.estimates
  | cons i J ih =>
    rw [Product.groupedSeries_cons,LocalTest.blend_term,Finsupp.antidiagonal_zero,sum_singleton,
      term_linear]
    refine (LocalTest.times_ae _ _).trans ?_
    filter_upwards [ih] with ω hω
    rw [Pi.mul_apply,hω]
    rfl

theorem letter_integrable (s : Setup v r) :
    Integrable (fun ω => ∏ i, (S (x i) (F i)).val ω) v.q.toMeasure := by
  let f := fun i => (embed (F i) : Test)
  have h := (Lp.memLp (term 0 (Product.groupedSeries s (Product.indices q) f x)).val).integrable
    (by norm_num)
  refine h.congr ((grouped_ae x s f _).trans (.of_forall fun ω => ?_))
  simp only [f,initial,Product.indices_prod]

theorem joint_residue (f : Fin q → Test) :
    τ (Product.joint a M f x) = letterIntegral v (fun i => term 0 (f i)) x := by
  rw [Product.joint,Product.observation,Pair.residue_eval,reading_origin,s.dynamics.law.initial]
  change (Meet.Reading.Orbit.source v.fixed).law (term 0 (Product.groupedSeries s (Product.indices q) f x)).val = _
  rw [Meet.Restart.Layer.law_integral]
  exact integral_congr_ae ((grouped_ae x s f _).trans (.of_forall fun _ => Product.indices_prod _))

theorem letter_smul (c : ℝ) :
    letterIntegral v (fun i => c • F i) x = c^q * letterIntegral v F x := by
  rw [letterIntegral,letterIntegral,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul c (S (x i) (F i)).val)] with ω h
  simp only [map_smul,Submodule.coe_smul_of_tower,h,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]

theorem letter_sub (s : Setup v r) (G : Fin q → regular v.fixed) (i : Fin q)
    (h : ∀ j, j ≠ i → F j = G j) :
    letterIntegral v F x - letterIntegral v G x =
      letterIntegral v (Function.update F i (F i-G i)) x := by
  rw [letterIntegral,letterIntegral,letterIntegral,← integral_sub (letter_integrable F x s)
    (letter_integrable G x s)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (S (x i) (F i)).val (S (x i) (G i)).val] with ω hω
  have hi := mem_univ i
  have he : ∏ j ∈ univ.erase i, (S (x j) (F j)).val ω = ∏ j ∈ univ.erase i, (S (x j) (G j)).val ω :=
    prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => (S (x j) (G j)).val ω) hi,
    ← mul_prod_erase _ (fun j => (S (x j) (Function.update F i (F i-G i) j)).val ω) hi,
    Function.update_self,map_sub,Submodule.coe_sub,hω,Pi.sub_apply,← he,← sub_mul]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
