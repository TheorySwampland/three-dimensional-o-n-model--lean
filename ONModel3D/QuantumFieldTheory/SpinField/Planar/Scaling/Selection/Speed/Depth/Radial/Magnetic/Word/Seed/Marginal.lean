module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Calibrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ChangeProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation

/-! Evaluate every finite product of translates on the actual cylinder,
coefficient by coefficient before taking a quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

variable {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}

open MeasureTheory Meet.Reading
open Meet.Restart.Layer (shiftMap unitTest)
open LocalTest (label_one)
variable {S : Finset Site}

theorem marginal (f : (↥S → A) → ℝ) (z : regular v.fixed)
    (hz : ⇑z.val =ᵐ[v.q.toMeasure] f ∘ S.restrict) :
    Profile.scalar (source a) f =
      subst a.inverse (reading s.dynamics.Q (embed z)) := by
  let u := fun x : ↥S → A => (LocalTest.label (hk := v.fixed)).mark S x (unitTest v.estimates)
  have he : z = ∑ x, f x • u x := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
    refine (Lp.ext (hz.trans (Meet.Terminal.evaluate_word v.q S f).symm)).trans ?_
    rw [Tests.expand]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [u,unitTest]
    rw [label_one v.estimates]
  have hm : reading s.dynamics.Q (embed z) =
      ∑ x, C (f x) * reading s.dynamics.Q (embed (u x)) := by
    apply MvPowerSeries.ext
    intro d
    simp only [reading,value_embed,map_sum,coeff_C_mul,he,map_smul,smul_eq_mul]
  rw [hm,← substAlgHom_apply (hasSubst_of_constantCoeff_zero a.centered)]
  simp only [map_sum,map_mul,substAlgHom_apply,subst_C]
  rfl

theorem pure_product (s : Setup v r) (g : Fin q → regular v.fixed)
    (y : Fin q → Site) (J : List (Fin q)) :
    ∃ z : regular v.fixed, groupedSeries s J (fun i => embed (g i)) y = embed z := by
  induction J with
  | nil => exact ⟨_,rfl⟩
  | cons i J ih =>
    obtain ⟨z,hz⟩ := ih
    rw [Product.groupedSeries_cons,hz,linear_embed,LocalTest.blend_embed,linear_embed]
    exact ⟨_,rfl⟩

theorem ordinary (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (c : Fin q → Fin 2) (y : Fin q → Site) (f : (↥S → A) → ℝ)
    (hf : ∀ᵐ ω ∂v.q.toMeasure, f (S.restrict ω) =
      ∏ i, (shiftMap v.fixed v.homogeneous (y i) (p.test (c i))).val ω) :
    Profile.scalar (source a) f = actual a p c y := by
  obtain ⟨z,hz⟩ := pure_product s (fun i => p.test (c i)) y (indices q)
  rw [actual,hz]
  apply marginal
  have hh := Response.grouped_ae y s (fun i => embed (p.test (c i))) (indices q)
  simp only [hz,initial,Product.indices_prod] at hh
  exact hh.trans (Filter.EventuallyEq.symm hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
