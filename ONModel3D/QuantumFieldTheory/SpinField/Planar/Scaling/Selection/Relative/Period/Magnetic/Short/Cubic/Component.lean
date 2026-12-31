module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The cubic projection of every fixed pair of finite words is exactly the polynomial part at rate one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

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
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

variable {a M} (V : Spectrum s 3) (h : Available s) {P : Fin q → Label s}
    {t : QuotientRing (Fin r) a.drift M}
    (ha : ∀ i, Advances a M t (P i)) {x : Cloud q} (hx : Function.Injective x)
    (O : Fin p → Label s) {y : Cloud p} (hy : Function.Injective (origin y))
    {l : ℕ} (hl : 0 < l)

include h ha hx hy hl

theorem lower (U : Spectrum s T) (μ : Dual ℝ B) :
    Pole.Modes 1 {1}ᶜ (fun n => μ (γ^(l*n) •
      ((t^q)^(l*n) * expansion a M U P O (smaller m (l*n) x) y -
        block a M V P O t 3 x y (l*n)))) := by
  let E := insert (3:ℝ) (Band.levels v T)
  have ht (n) : ∑ e ∈ E, block a M U P O t e x y n =
      (t^q)^n * expansion a M U P O (smaller m n x) y := by
    rw [expansion_sum]
    by_cases he : (3:ℝ) ∈ Band.levels v T
    · rw [show E = Band.levels v T from insert_eq_of_mem he]
    rw [show E = insert (3:ℝ) (Band.levels v T) from rfl,sum_insert he,
      show block a M U P O t (3:ℝ) x y n = 0 from
        sum_eq_zero fun j _ => (he (Band.level_mem j)).elim,zero_add]
  have hs (n) : (t^q)^n * expansion a M U P O (smaller m n x) y - block a M V P O t 3 x y n =
      ∑ e ∈ E.erase (3:ℝ), block a M U P O t e x y n := by
    rw [← ht,← block_change a M U V P O t h le_rfl hx hy,sum_erase_eq_sub (mem_insert_self _ _)]
  simp only [hs,Finset.smul_sum,map_sum]
  refine Pole.modes_sum (E.erase 3)
    (fun e n => μ (γ^(l*n) • block a M U P O t e x y (l*n))) fun e he => ?_
  exact (layer U e h ha hx O y l).modes (rate (v := v) e hl (mem_erase.mp he).1) μ

theorem component (ht : ρ t = b^(-Δ)) (hΔ : 0 < Δ) :
    Pole.Component 1 (fun n => γ^(l*n) • ((t^q)^(l*n) *
        direct a M P O (smaller m (l*n) x) y))
      (fun n => γ^(l*n) • block a M V P O t 3 x y (l*n)) := by
  have hb := one_pos.trans (Smooth.base_one v)
  have he : γ*b^(-(3:ℝ)) = 1 := by
    rw [Real.rpow_neg hb.le,Real.rpow_ofNat,mul_inv_cancel₀ (by positivity)]
  have hp := layer V 3 h ha hx O y l
  rw [he,one_pow] at hp
  refine ⟨hp.polynomial,fun μ => ?_⟩
  obtain ⟨T,hT,hw⟩ :=
    ((eventually_ge_atTop (3:ℝ)).and (remainder a M h P O hx hy ht hΔ hl)).exists
  obtain ⟨U⟩ := h.2 T hT
  have hh := (Pole.Modes.small (p := 1) («S» := {1}ᶜ) (hw U μ)).add (lower V h ha hx O hy hl U μ)
  simp only [← map_add,← smul_add,mul_sub,sub_add_sub_cancel] at hh
  simpa only [smul_sub] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
