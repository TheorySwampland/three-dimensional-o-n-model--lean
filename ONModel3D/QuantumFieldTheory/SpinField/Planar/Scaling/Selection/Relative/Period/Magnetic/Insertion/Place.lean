module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A centered insertion travels to any admissible sphere by translation and dilation. The volume compensation does not depend on the number or units of the external legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud region origin locations)
open Letter.Period.Magnetic.Short.Free (Fields placed placed_center placed_unit)
open Network.Flow (Family Sphere)
open Network.Flow.Mark (Exterior)
open Smooth (positions)
variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

local notation "Φ" => Pair.jetRead a M (lower a M ψ)

theorem source_translate {x : Region q} {y : Vector} (hx : front y x ∈ separated (q+1))
    (k : Fin q → Fin 2) (z : Vector) :
    source p w U.spectrum U.seed ψ u (Smooth.translateReal z x) k (z+y) =
      source p w U.spectrum U.seed ψ u x k y := by
  have he : front (z+y) (Smooth.translateReal z x) = Smooth.translateReal z (front y x) := by
    funext i
    obtain ⟨i,j⟩ := i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [source_read,source_read,he]
  exact sum_congr rfl fun i _ => by rw [Smooth.kernel_translateReal a M U.prepared.available _ z hx]

theorem factor_placed (g : Sphere) (O : Family) :
    Short.Cubic.factor M U (placed g O) =
      Short.Cubic.factor M U O * U.charge M g.2.val ^ O.1 := by
  rw [Short.Cubic.factor,placed_unit a M _ (U.charge_mul M),Short.Cubic.factor]
  exact (congrArg (_ * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm

variable {ψ u} (hu : Moves a M w ψ u) (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
include hu hl

set_option maxHeartbeats 1600000 in
theorem source_placed (g : Sphere) {O : Family} (ho : Exterior O) (hn : 0 < O.1) :
    g.2.val^3 • density p w U ψ u (placed g O) g.1 = density p w U ψ u O 0 := by
  obtain ⟨q,O⟩ := O
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 from hn.ne')
  let O' : Family := ⟨q+1,O⟩
  let x : Region (q+1) := region (locations O')
  have hx : front 0 x ∈ separated (q+2) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  have hs : front (g.2.val • (0:Vector)) (g.2.val • x) ∈ separated (q+2) := by
    have he : front (g.2.val • (0:Vector)) (g.2.val • x) = g.2.val • front 0 x := by
      funext i
      obtain ⟨i,j⟩ := i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]
    intro i j hij
    apply hx
    have hh : g.2.val • positions (front 0 x) i = g.2.val • positions (front 0 x) j := hij
    exact smul_right_injective Vector g.2.property.ne' hh
  have hy : region (locations (placed g O')) = Smooth.translateReal g.1 (g.2.val • x) := by
    funext i
    exact congrFun (placed_center g O' i.1) i.2
  have ht := source_translate p w U ψ u hs (colorAt O') g.1
  rw [smul_zero,add_zero] at ht
  have h := scaled_at p w U hu hl hx (colorAt O') g.2
  rw [smul_zero] at h
  have hh := congrArg (Φ (Short.Cubic.factor M U O') * ·) h
  rw [← ht] at hh
  change g.2.val^3 • (Φ (Short.Cubic.factor M U (placed g O')) *
    source p w U.spectrum U.seed ψ u (region (locations (placed g O'))) (colorAt O') g.1) =
    Φ (Short.Cubic.factor M U O') * source p w U.spectrum U.seed ψ u x (colorAt O') 0
  rw [hy,factor_placed,map_mul,map_pow,mul_assoc,← mul_smul_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
