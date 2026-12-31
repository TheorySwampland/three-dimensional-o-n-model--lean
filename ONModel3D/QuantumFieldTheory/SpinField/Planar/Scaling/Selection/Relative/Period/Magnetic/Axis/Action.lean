module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Near
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Invariant

/-! Signed changes of a magnetic input commute with the local part
of the response. The derivative of its scalar factor is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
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

open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Letter.Packet.Field.Low (Outer Inner)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open NonGaussian (betaChi)
open Short.Spin (Seed label rotate vector)
open Band (EnergyIndex cut)
open Smooth (turn turnMatrix turn_entry neutral)
open Selection.Return.Local.Response

variable {a M} {n : ℕ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ : ℝ} {e : ℝ}
    (V : Spectrum s 3) (p : Seed v) (hu : Moves a M w ψ u)

local notation "D" => EnergyIndex v 3 Δ
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "J" => Jet ℂ n

theorem agrees {x y : Test} {t : R} (h : Short.Scaled a M (a.eval M t) x y) :
    Product.Agrees a M x (t • y) := by
  intro L
  change a.eval M (Series.read L x) = a.eval M (Series.read L (t • y))
  rw [h (Series.read L),map_smul,smul_eq_mul,map_mul]

include hu in
theorem near_scalar (hχ : Cutoff χ ρ) (k : ℕ) (H : Test →ₗ[R] R) {x y : Test} {t : R}
    (h : Short.Scaled a M (a.eval M t) x y) :
    nearJet a M (lower a M ψ) w u χ k H x =
      Φ (a.eval M t) * nearJet a M (lower a M ψ) w u χ k H y +
        RealJet.dot n (ψ (a.eval M t)) * Φ (a.eval M (H y)) := by
  rw [nearJet_agrees hu χ k H (agrees h)]
  have he := nearJet_combination hu hχ k H (fun _ : Unit => t) (fun _ => y)
  simp only [Fintype.sum_unique] at he
  exact he

theorem near_turn (g : Group3) (hg : g.1 = 1) (χ : Vector → ℝ) (k : ℕ)
    (H : Test →ₗ[R] R) (x : Test) (φ : B →ₐ[ℝ] RealJet n) (w : Letter.Period.Neutral s)
    (u : Fin r → J) :
    nearJet a M φ w u χ k (H.comp (turn v r g)) x =
      nearJet a M φ w u χ k H (turn v r g x) := by
  have h₁ (y : Site) : insertedJet a M φ u (H.comp (turn v r g)) x w.centered y =
      insertedJet a M φ u H (turn v r g x) w.centered y := by
    refine sum_congr rfl fun l _ => ?_
    change u l * (φ (a.eval M (H (turn v r g (blend x _))))).val = _
    rw [Smooth.turn_blend,Smooth.turn_shift,Smooth.turn_centered,v.sites,hg,map_one]
    rfl
  have h₂ : markJet a M φ u (H.comp (turn v r g)) x = markJet a M φ u H (turn v r g x) := by
    refine sum_congr rfl fun l _ => ?_
    rw [Smooth.turn_partial]
    rfl
  simp only [nearJet,h₁,h₂]

include hu in
theorem near_covariant (hχ : Cutoff χ ρ) (k : ℕ) (g : Group3) (hg : g.1 = 1)
    (hd : Δ ≤ 3) (i : D) {x y : Test} {t : ℝ}
    (h : Short.Scaled a M (algebraMap ℝ B t) (turn v r g x) y) :
    ∑ j, Φ (rotate a M V Δ g i j) *
        nearJet a M (lower a M ψ) w u χ k (rowAt V j k) x =
      algebraMap ℝ J t * nearJet a M (lower a M ψ) w u χ k (rowAt V i k) y := by
  let H := (rowAt V i k).comp (turn v r g)
  have hH (z : Test) : a.eval M (H z) =
      ∑ j, rotate a M V Δ g i j * a.eval M (rowAt V j k z) := by
    change V.entry a M i (((Selection.Return.Local.posterior s)^k) (turn v r g z)) = _
    rw [← Selection.Return.Local.Response.turn_power,turn_entry a M g V hd]
    rfl
  have h₁ := nearJet_reading (w := w) (u := u) (lower a M ψ) hχ k (fun j => rowAt V j k)
    (rotate a M V Δ g i) hH x
  have h₂ : a.eval M (C t) = algebraMap ℝ B t := (a.eval M).commutes _
  have h₃ : RealJet.dot n (ψ (a.eval M (C t))) = 0 := by
    simp only [hu.chain,pderiv_C,map_zero,Subalgebra.coe_zero,mul_zero,sum_const_zero]
  have hh := near_scalar hu hχ k (rowAt V i k) (t := C t) (x := turn v r g x) (y := y)
    (by rw [h₂]; exact h)
  rw [h₃,zero_mul,add_zero,h₂,AlgHom.commutes] at hh
  exact h₁.symm.trans ((near_turn g hg χ k (rowAt V i k) x _ w u).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
