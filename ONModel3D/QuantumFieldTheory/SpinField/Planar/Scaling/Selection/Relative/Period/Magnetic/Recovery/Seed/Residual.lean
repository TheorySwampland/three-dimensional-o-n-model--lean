module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Real
public import Mathlib.Tactic.Abel

/-! A symmetric test with summable low coordinates and summable forcing has an absolutely summable real trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Letter.Packet (Absolute)
open Meet.Restart.Layer (advance)
open Band (readings Spectrum)
open Meet.Reading

local notation "Sym₀" => v.U.reynolds v.fixed
local notation "P₀" => advance v.homogeneous v.estimates

theorem coordinate_sum {ι : Type} [Fintype ι] (J : (ι → ℝ) →ₗ[ℝ] regular v.fixed)
    (x : ℕ → ι → ℝ) (h : ∀ i, Summable (fun n => ‖x n i‖)) :
    Absolute fun n => J (x n) := by
  have he (n : ℕ) : J (x n) = ∑ i, x n i • J (Pi.single i 1) := by
    rw [← show J (∑ i, x n i • Pi.single i 1) = ∑ i, x n i • J (Pi.single i 1) by
      rw [map_sum]; simp only [map_smul]]
    apply congrArg J
    funext i
    simp [Pi.single_apply]
  simp_rw [he]
  exact sum_absolute univ (fun i n => x n i • J (Pi.single i 1))
    (fun i _ => scalar_absolute (h i) _)

include a in
theorem residual (V : Spectrum s 3) (x : ℕ → regular v.fixed)
    (hx : ∀ n, Sym₀ (x n) = x n)
    (hJ : ∀ i, Summable fun n => ‖readings v 3 (x n) i‖)
    (hu : Absolute fun n => x (n+1) - P₀ (x n)) : Absolute x := by
  obtain ⟨D,J,hd,h₁,h₂,he⟩ := projected v
  let y n := D (x n)
  let z n := J (readings v 3 (x n))
  have hy (n) : y n = x n - z n := he _ (hx n)
  have hz : Absolute z := coordinate_sum J (fun n => readings v 3 (x n)) hJ
  have hp := extends_admits (v := v) (Letter.Packet.extends_advance v.homogeneous v.estimates)
  have h : Absolute y := by
    refine driven P₀ D (fun w => high_decay (h₁ w) (h₂ w))
      (fun i => (hp.pow i).comp hd) ?_ ?_ ?_
    · intro n
      simp only [y,he _ (h₁ (x n)),h₂,map_zero,sub_zero]
    · intro n
      have hi : Sym₀ (P₀ (y n)) = P₀ (y n) := by
        simp only [y,v.U.reynolds_advance,h₁]
      rw [he _ hi]
      simp only [y,high_step a V (h₂ (x n)),map_zero,sub_zero]
    have ht : Absolute (fun n => z (n+1)) := fun k p hp =>
      (summable_nat_add_iff 1).mpr (hz k p hp)
    have hb := add_absolute (sub_absolute hu ht) (hp.run hz)
    have hh : (fun n => y (n+1) - P₀ (y n)) =
        (fun n => x (n+1) - P₀ (x n) - z (n+1) + P₀ (z n)) := by
      funext n
      rw [hy,hy,map_sub]
      abel
    exact hh.symm ▸ hb
  have hi : (fun n => y n + z n) = x := funext fun n => by rw [hy,sub_add_cancel]
  exact hi ▸ add_absolute h hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
