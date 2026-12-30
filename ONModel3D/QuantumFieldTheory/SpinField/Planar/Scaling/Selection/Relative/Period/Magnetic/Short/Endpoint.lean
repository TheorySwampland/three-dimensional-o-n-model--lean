module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Asymptotic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Word
import Mathlib.Tactic.Ring

/-! Restore all leg units and project the short-cluster expansion
to the quotient seen by stationary arcs. The exterior word can
use arbitrary positive units and any fixed separated positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Network.Flow (Family Plain join leaf)
open Network.Flow.Slot (shrinkBy)
open Letter.Period.Magnetic.Germ (WeakBound)
open Critical (Spacing)

theorem Leading.map {J R : Type} [CommRing J] [Algebra ℝ J] [CommRing R] [Algebra ℝ R]
    {H : Family → J} {b : Spacing} {γ : ℝ} {h : J} (he : Leading H b γ h)
    (φ : J →ₐ[ℝ] R) : Leading (φ ∘ H) b γ (φ h) := by
  refine ⟨he.unit.map φ,fun I hI hi ho => ?_⟩
  obtain ⟨c,hc⟩ := he.odd I hI hi ho
  refine ⟨φ ∘ c,fun O hO hy hz L => ?_⟩
  obtain ⟨C,hC⟩ := hc O hO hy hz (L.comp φ.toLinearMap)
  refine ⟨C,fun n => ?_⟩
  simpa only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_smul,map_sub,map_mul,map_sum,
    map_pow,Function.comp_apply] using hC n

theorem unit_of_residue {J : Type} [CommRing J] [Algebra ℝ J] (ρ : J →ₐ[ℝ] ℝ)
    {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)
    {x : J} (hx : ρ x ≠ 0) : IsUnit x := by
  let c := algebraMap ℝ J ((ρ x)⁻¹)
  have hm : c * x - 1 ∈ RingHom.ker ρ.toRingHom := by
    change ρ (c*x-1) = 0
    rw [map_sub,map_mul,map_one,show ρ c = (ρ x)⁻¹ from ρ.commutes _,inv_mul_cancel₀ hx,sub_self]
  have he := Ideal.pow_mem_pow hm N
  rw [hn,Ideal.mem_bot] at he
  have hu := (show IsNilpotent (c*x-1) from ⟨N,he⟩).isUnit_one_add
  rw [add_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_right hu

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

variable {p q : ℕ} {T : ℝ}
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)

variable {W : Fin 2 → Label s} {V : Spectrum s 3} {α : ℝ}
    {t : QuotientRing (Fin r) a.drift M} {χ : ℝ → QuotientRing (Fin r) a.drift M}

theorem endpoint (h : Available s) (hΔ : 0 < Δ)
    (ht : residue a.drift M a.experiment.zero t = b^(-Δ)) (h₀ : χ 1 = 1)
    (hχ : ∀ n : ℕ, ∀ x > (0:ℝ), χ ((b⁻¹)^n*x) = t^n * χ x)
    (hp : ∀ I : Family, Plain I → Function.Injective (locations I) → Odd I.1 →
      ∃ c, Principal a M V (tags W I) W (locations I) t α c) :
    Leading (moment a M W χ) (radix m) (b^α) t := by
  have hu : IsUnit t := unit_of_residue _ (residue_nil a.drift M a.experiment.zero)
    (by rw [ht]; exact (Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _).ne')
  refine ⟨hu,fun I hI hi ho => ?_⟩
  obtain ⟨c,hc⟩ := hp I hI hi ho
  refine ⟨fun j => units χ I * c j,fun O _ hy hz => ?_⟩
  have he : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => hz j hj,hy⟩
  have hw := hc.asymptotic h ht hΔ hi (tags W O) he
  have hb := Network.Flow.Slot.bound_mul (units χ O * units χ I) hw
  have hs : ∑ j, units χ I * c j *
      moment a M W χ (join O (leaf (Network.Flow.Frame.unit,j))) =
        units χ O * units χ I * primary a M W (tags W O) (locations O) c := by
    rw [primary,mul_sum]
    exact sum_congr rfl fun j _ => by rw [moment_central a M W χ h₀]; ring
  simp only [moment_smaller a M W χ hχ,hs]
  simp only [mul_smul_comm,mul_sub] at hb
  simpa only [mul_left_comm (units χ O * units χ I) (t^_)] using hb

theorem endpoint_project (h : Leading (moment a M W χ) (radix m) (b^α) t) :
    Leading (Separated.project a.drift M ∘ moment a M W χ) (radix m) (b^α)
      (Separated.project a.drift M t) :=
  h.map _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
