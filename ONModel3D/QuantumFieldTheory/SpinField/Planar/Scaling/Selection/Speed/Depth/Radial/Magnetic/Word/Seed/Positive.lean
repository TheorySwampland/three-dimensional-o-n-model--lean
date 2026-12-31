module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Axis

/-! Obtain the eventually positive real denominator from the scaled
pair limit itself. There is no global sign assumption on raw correlations. -/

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


open Letter.Period.Magnetic.Short
open Profile (reduce)
local notation "π₀" => Letter.Period.Separated.project a.drift M
variable {a} {z : MvPowerSeries (Fin r) ℝ}

open Profile (Realizes Tracks arcMap Panel)
open WordJet (Direction)
open UniqueCFT.Rigidity.Arc (complexSeries)
variable {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
  {T : ℕ → Panel A}
theorem pair_pos (h : Prepared a V p t α) (hα : Δ < α)
    (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    {P : Cloud 2} (hP : Function.Injective P)
    {U : MvPowerSeries (Fin r) ℝ}
    (hz : Matches a M V p P (fun _ => 0) (fun _ => U) 1) :
    ∀ᶠ j in atTop, 0 < constantCoeff
      (actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j P))) := by
  let g (j : ℕ) := actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j P))
  let u j := PowerSeries.constantCoeff (weight a ρ t U j)
  have hh : Tendsto (fun j => u j * u j * constantCoeff (g j)) atTop (𝓝 1) := by
    have hc := pair M h hα hr ha hk hP hz 0 (Nat.zero_le _)
    have he (j : ℕ) : PowerSeries.constantCoeff (ρ (g j)) = constantCoeff (g j) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hr.initial ha]
    change Tendsto (fun j => Complex.ofReal (PowerSeries.coeff 0
      (weight a ρ t U j * weight a ρ t U j * ρ (g j)))) atTop
      (𝓝 (PowerSeries.coeff 0 ((1:PowerSeries ℂ)*1))) at hc
    simpa only [Function.comp_def,u,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      he,Complex.ofReal_re,map_one,one_mul,Complex.one_re] using
      (Complex.continuous_re.tendsto _).comp hc
  filter_upwards [hh.eventually_const_lt zero_lt_one] with j hj
  exact pos_of_mul_pos_right hj (mul_self_nonneg (u j))

theorem valid (h : Prepared a V p t α) (hα : Δ < α)
    (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ n ≤ M, PowerSeries.coeff n (φ (complexSeries _ (a.drift i))) = 0)
    {P : Fin q → Cloud 2} (hP : ∀ i, Function.Injective (P i))
    {u : Fin q → MvPowerSeries (Fin r) ℝ}
    (hz : ∀ i, Matches a M V p (P i) (fun _ => 0) (fun _ => u i) 1)
    (e : ∀ j, Fin q ≃ ↥(T j).legs)
    (hfull : ∀ j, ∀ i, i ∈ (T j).legs)
    (hpos : ∀ᶠ j in atTop,
      (∀ o ∈ (T j).atoms, 0 < (T j).mass (source a) ((T j).joint o)) ∧
      ∀ o i, 0 < (T j).mass (source a) ((T j).marginal o i))
    (hpair : ∀ i, ∀ᶠ j in atTop,
      Profile.scalar (source a) ((T j).pair (e j i).val) =
        actual a p (fun _ => 0 : Fin 2 → Fin 2) (sites (snap m j (P i)))) :
    ∀ᶠ j in atTop, (T j).Positive ((T j).mass (source a)) := by
  have hp (i : Fin q) : ∀ᶠ j in atTop, 0 < (T j).mass (source a) ((T j).pair (e j i).val) := by
    filter_upwards [pair_pos M h hα hr ha hk (hP i) (hz i),hpair i] with j hj he
    rwa [Panel.mass,he]
  filter_upwards [hpos,eventually_all.mpr hp] with j hj he
  refine ⟨hj.1,hj.2,fun i => ?_⟩
  obtain ⟨k,hk'⟩ := (e j).surjective ⟨i,hfull j i⟩
  simpa only [hk'] using he k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
