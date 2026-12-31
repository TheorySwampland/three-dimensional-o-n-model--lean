module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Vacuum

/-! Transport equality of the tiny-unit readings back to every
moment. The normalization and position kernel are kept together. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Critical Filter
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Selection.Return.Local
open Smooth (Available Label Region separated kernel)
open Letter.Period.Magnetic.Short
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Separated (project)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (u : Fields a α) (M : ℕ)
    {κ J : Type} {H : Frame κ} [CommRing J] [Algebra ℝ J]
    {φ ψ : Letter.Period.Separated.Quotient a.drift M →ₐ[ℝ] J}

local notation "χ" => u.charge M
local notation "π₀" => project a.drift M
local notation "U" => u.read (J := Letter.Period.Separated.Quotient a.drift M) M π₀
local notation "B" => QuotientRing (Fin r) a.drift M

open Letter.Period.Magnetic.Short.Free (functional_word value)
open Spin (label)
local notation "W" => label u.spectrum u.seed

theorem units_eq (hb : H.period = (width m : ℝ)) (h : reads φ ψ U H) (w : Family) :
    φ (π₀ (units χ w)) = ψ (π₀ (units χ w)) := by
  simp only [units,map_prod,charge_eq u M hb h]

theorem units_unit (w : Family) : IsUnit (π₀ (units χ w)) := by
  rw [units,map_prod]
  exact IsUnit.prod_univ_iff.mpr fun i => unit_charge u M _ (w.2 i).first_pos

theorem all_moments (hb : H.period = (width m : ℝ))
    (h : reads φ ψ U H) (w : Family) :
    φ (Mark.moment U w) = ψ (Mark.moment U w) := by
  by_cases hn : w.1 = 0
  · rw [u.empty_word (J := Letter.Period.Separated.Quotient a.drift M) M π₀ w hn,map_one,map_one]
  by_cases hp : Function.Injective (locations w)
  · obtain ⟨n,he⟩ := h.tiny_equal hn hp
    have hv (z : Family) (hz : Function.Injective (locations z)) :
        Mark.moment U z = π₀ (units χ z) *
          (π₀ (u.norm M)^z.1 * π₀ (kernel a M (tags W z) (region (locations z)))) := by
      rw [Fields.read,functional_word,Letter.Period.Magnetic.Short.Free.value,ite_eq_left hz,Letter.Period.Magnetic.Short.moment,map_mul]
      exact mul_left_comm (π₀ (u.norm M)^z.1) (π₀ (units χ z)) _
    rw [hv _ (show Function.Injective (locations (tiny w (H.finer n))) from hp),
      map_mul φ,map_mul ψ,units_eq u M hb h] at he
    rw [hv w hp,map_mul φ,map_mul ψ,units_eq u M hb h]
    exact congrArg (_ * ·) (((units_unit u M (tiny w (H.finer n))).map ψ).mul_right_inj.mp he)
  rw [Fields.read,functional_word,Letter.Period.Magnetic.Short.Free.value,ite_eq_right hp,map_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
