module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic

/-! The constant coefficient of the magnetic reading is the normalized physical kernel on separated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Network.Flow.Mark (word encode encode_word Agrees inside Interior)
open Network.Flow (fieldAt)
open Network.Mobius (Table)
open Equator.Rigid (normalizedKernel)
open Spin (label Seed Prepared)

local notation "τ" => residue a.drift M a.experiment.zero
local notation "K" => normalizedKernel Q

theorem encode_monic (Δ : ℝ) (w : Family) :
    encode Δ (word ℝ w) = units (fun x => x^Δ) w •
      Table.monic (fun i => (w.2 i).pin.2.2) (locations w) := by
  have ht (x : Item) : x.pin.2.1.val = x.first := by cases x <;> rfl
  have hx (x : Item) : x.pin.1 = x.center := by cases x <;> rfl
  rw [encode_word]
  simp only [fieldAt,ht,hx,Finset.prod_smul]
  rfl

variable {a} {V : Spectrum s 3} {p : Seed v} {t z : MvPowerSeries (Fin r) ℝ} {α : ℝ}

theorem agrees (hp : Prepared a V p t α) (h : Plane.Vertex.Joint Q)
    (hΔ : 0 ≤ Δ) (hz : constantCoeff z = 1) :
    Agrees (functional a M τ (label V p) (a.eval M ∘ Power.character t b)
      (τ (a.eval M (Power.inverseRoot z)))) K Δ := by
  let L := functional a M τ (label V p) (a.eval M ∘ Power.character t b)
    (τ (a.eval M (Power.inverseRoot z)))
  intro y hy
  refine Submodule.span_induction (p := fun v _ => L v = Table.value K (encode Δ v)) ?_
    (by rw [map_zero,map_zero,map_zero])
    (fun _ _ _ _ ha hb => by rw [map_add,map_add,map_add,ha,hb])
    (fun _ _ _ ha => by rw [map_smul,map_smul,map_smul,ha]) hy
  rintro _ ⟨w,hw,rfl⟩
  change Network.Flow.Mark.moment L w = _
  dsimp only [L]
  have hx : Function.Injective (locations w) := hw.2
  rw [functional_word,value,ite_eq_left hx,moment,map_mul,encode_monic,map_smul,smul_eq_mul,
    Table.value_monic (Table.symmetric v.system.geometry.conformal) _ hx,
    Pair.residue_eval,Power.inverseRoot_at _ hz,one_pow,one_mul]
  refine congrArg₂ (· * ·) ?_
    (Ordinary.origin a M hp.available h V p hp.full hΔ (hp.lower.trans hp.upper) _
      (fun i => (w.2 i).pin.2.2) _ hx)
  simp only [units,map_prod,Function.comp_apply,Pair.residue_eval,
    Power.character_at t b (Smooth.base_one v) hp.base]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
