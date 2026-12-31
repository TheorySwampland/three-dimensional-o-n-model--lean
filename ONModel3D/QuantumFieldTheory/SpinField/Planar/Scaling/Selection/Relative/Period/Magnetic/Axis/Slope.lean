module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Color

/-! The near response of a magnetic leg has one scalar magnetic
coefficient in every spectral cutoff. -/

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

open Short.Spin (turn_input rotate_signed reflect exchange)
open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)

def Slope (w : Letter.Period.Neutral s) (ψ : B →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → J) (χ : Vector → ℝ) (γ : J) : Prop :=
  ∀ {T : ℝ} (W : Spectrum s T) (j : EnergyIndex v T Δ) (l : Fin 2),
    Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt W j k) ((label V p l).input k))
      (γ * Pair.jetRead a M (lower a M ψ) (W.entry a M j ((label V p l).input 0)))

include hu

theorem covariant (h : Available s) (hd : Δ ≤ 3) (hχ : Cutoff χ ρ)
    (x : Fin 2 → D → J) (hx : ∀ l i,
      Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V i k) ((label V p l).input k)) (x l i))
    (g : Signed (Fin 2)) (l : Fin 2) :
    ((rotate a M V Δ (1,g)).map Φ).mulVec (x l) =
      algebraMap ℝ J (g.sign l) • (x (g.perm l)) := by
  funext i
  have h₁ := Settles.sum («J» := univ) fun j _ => (hx l j).linear
    (LinearMap.mulLeft ℝ (Φ (rotate a M V Δ (1,g) i j)))
  have h₂ := (hx (g.perm l) i).linear (LinearMap.mulLeft ℝ (algebraMap ℝ J (g.sign l)))
  refine h₁.unique (fun ℓ => (h₂ ℓ).congr fun k => congrArg ℓ ?_)
  exact (near_covariant V hu hχ k (1,g) rfl hd i
    (turn_input a M V p h hd (1,g) l (g.perm l) _ (rotate_signed a M V p hd g l) k)).symm

set_option maxHeartbeats 1000000 in
theorem near_slope (h : Available s) (hd : Δ ≤ 3) (hfull : Full (normalizedKernel Q) Δ)
    {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ f) (hχ : Cutoff χ ρ) :
    ∃ γ, Slope (a := a) (M := M) V p w ψ u χ γ := by
  choose x hx using fun (l : Fin 2) (j : D) =>
    exists_near h hν hS hf hQ (V.outside.low le_rfl) hu V (label V p l) hχ j
  have hc := covariant V p hu h hd hχ x hx
  have h₁ := hc halfTurn.2 0
  have h₂ := hc reflect.2 0
  have h₃ := hc exchange.2 0
  rw [show halfTurn.2.sign 0 = -1 from rfl,map_neg,map_one,neg_one_smul] at h₁
  rw [show reflect.2.sign 0 = -1 from rfl,map_neg,map_one,neg_one_smul] at h₂
  rw [show exchange.2.sign 0 = 1 from rfl,map_one,one_smul] at h₃
  obtain ⟨γ,hγ⟩ := scalar a M V p Φ hfull hd (x := x) h₁ h₂ h₃
  refine ⟨γ,?_⟩
  intro T W j l
  let d (i : D) : B := W.entry a M j ((V.layer Δ).column i)
  have he (z : Test) : W.entry a M j z = ∑ i, d i * V.entry a M i z :=
    (V.dual Δ).compatible (a.eval M) (a.eval_tail M) le_rfl hd V.outside V.inside (W.dual Δ) j z
  have ht := Settles.sum («J» := univ) fun i _ => (hx l i).linear (LinearMap.mulLeft ℝ (Φ (d i)))
  have hk : γ * Φ (W.entry a M j ((label V p l).input 0)) = ∑ i, Φ (d i) * x l i := by
    rw [he,map_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,hγ,mul_left_comm]
    exact congrArg (fun y => Φ (d i) * (γ * Φ y)) (congrFun (Short.Spin.column_label a M V p l) i)
  rw [hk]
  refine fun ℓ => (ht ℓ).congr fun k => congrArg ℓ ?_
  exact (nearJet_reading (lower a M ψ) hχ k (fun i => rowAt V i k) d
    (fun z => he (((Selection.Return.Local.posterior s)^k) z)) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
