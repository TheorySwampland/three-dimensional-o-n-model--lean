module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Join

/-! For each fixed separated word every magnetic scaling cost is at
most exponential at a finite jet order. A single replacement estimate
at arbitrary exponential precision therefore suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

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


open Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Seed (Stencil)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)
open WordJet (Direction testNorm)
local notation "R" => MvPowerSeries (Fin r) ℝ

def Accurate (v : Model Q Δ m (A × Tag.Bits)) (g k : ℕ) (D : Stencil q)
    (ρ : R →+* Direction) (p : Letter.Pattern (A × Tag.Bits) → R) (M : ℕ) :=
  ∀ B ≥ (1:ℝ), ∀ᶠ j in atTop, ∀ u : Finset (Index (D.order m j)), ∀ i ∉ u,
    charge v.K (shell m g (thickness k j)) (Seed.mark v) (D.order m j) ρ p M u i ≤
      ((2*B)⁻¹)^j

private theorem payment (B x y : ℝ) (hB : 1 ≤ B) (j : ℕ) :
    x * B^j * (y * ((2*B)⁻¹)^j) = x*y * ((2:ℝ)⁻¹)^j := by
  rw [mul_mul_mul_comm x (B^j),← mul_pow,mul_inv,mul_left_comm,
    mul_inv_cancel₀ (zero_lt_one.trans_le hB).ne',mul_one]

theorem release {g k M : ℕ} {D : Stencil q} {ρ : MvPowerSeries (Fin r) ℝ →+* Direction}
    (ht : Accurate v g k D ρ (Seed.source a) M)
    (t : MvPowerSeries (Fin r) ℝ) (u : Fin q → R) :
    Seed.Released a (Seed.physical v h hp) ρ M t D.x D.c u
      (fun j => sample v g k j (D.order m j)) := by
  intro n hn
  let X := ∏ i, ρ (u i)
  let U := ρ (Seed.unit a t)^q
  let B := max 1 (testNorm M 1 U)
  have hB : 1 ≤ B := le_max_left _ _
  have ht₀ : Tendsto (fun j : ℕ => testNorm M 1 X * q * ((2:ℝ)⁻¹)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul (testNorm M 1 X * q)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht₀
  filter_upwards [ht B hB] with j hj
  let Y := shell m g (thickness k j)
  have he := total v.K Y (Seed.mark v) (D.order m j) ρ (Seed.source a) hj
  have hl : (D.order m j).length = q := List.length_ofFn
  conv_rhs at he => rw [hl]
  have hw : (∏ i, Seed.weight a ρ t (u i) j) = X * U^j := by
    simp only [X,U,Seed.weight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      pow_right_comm _ j q]
  rw [hw,← word a h hp Y D j,← payment B _ _ hB]
  exact price hn X U _ (le_max_right _ _) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
