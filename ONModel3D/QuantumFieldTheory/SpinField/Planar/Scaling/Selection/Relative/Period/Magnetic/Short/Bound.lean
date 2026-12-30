module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each chosen accuracy the expansion of an arbitrary fixed
cluster has a remainder of that order in every scalar test of
the stationary quotient. Both endpoint configurations are real. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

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

private theorem offset {d e n k : ℕ} (hk : d ≤ k) (hn : k+e ≤ n)
    {z : ℝ} (hz : 0 < z) (C : ℝ) :
    C * z^(n-d-(n-k-e)) = (C*z^e/z^d) * z^k := by
  have he : n-d-(n-k-e)+d = e+k := by omega
  rw [div_mul_eq_mul_div,eq_div_iff (pow_pos hz d).ne',mul_assoc,← pow_add,he,pow_add,mul_assoc]

theorem bound (h : Available s) (P : Fin q → Label s) (O : Fin p → Label s)
    {x : Cloud q} {y : Cloud p} (hx : Function.Injective x) (hy : Function.Injective (origin y))
    (N : ℕ) (L : Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop,
      |L (direct a M P O (smaller m k x) y - expansion a M V P O (smaller m k x) y)| ≤
        C * ((b^N)⁻¹)^k := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨d,K₁,h₁⟩ := depth hb hy
  obtain ⟨e,K₂,h₂⟩ := depth hb hx
  let K := max 0 (max K₁ K₂)
  have hK : 0 ≤ K := le_max_left _ _
  have hK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T₀,h₀⟩ := Smooth.high_small a M h O P hK d N L
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨C,hC,H,hR⟩ := h₀ T hT V
  let z := (b^N)⁻¹
  have hz : 0 < z := by unfold z; positivity
  refine ⟨C*z^e/z^d,by positivity,?_⟩
  filter_upwards [apart hb hx hy,eventually_ge_atTop (H+d)] with k hxy hk
  refine le_of_tendsto (high_limit a M V P O h hxy hy L).abs ?_
  filter_upwards [h₁,(tendsto_sub_atTop_nat k).eventually h₂,
    eventually_ge_atTop (k+e)] with n hy₁ hx₁ hn
  have hY := hy₁.mono hK₁
  have hX := hx₁.mono hK₂
  have hh := hR n (n-k-e) (n-d) (by omega) (by omega)
    (sites (snap m n (origin y))) (sites (snap m (n-k) x))
    hY.1 hY.2 hX.1 hX.2
  rw [snap_origin] at hh
  rw [high,snap_smaller (show k ≤ n by omega)]
  exact hh.trans_eq (offset (by omega : d ≤ k) hn hz _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
