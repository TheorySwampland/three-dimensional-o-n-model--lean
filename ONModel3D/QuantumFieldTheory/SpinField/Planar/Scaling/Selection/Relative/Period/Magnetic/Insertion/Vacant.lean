module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Static
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For an empty exterior, the dilation identity forces the insertion density to be zero. Translation extends this from the origin to any point. -/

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

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

variable {u ψ} (hu : Moves a M w ψ u)
include hu

set_option maxHeartbeats 2200000 in
theorem vacant (x : Cloud 0) (k : Fin 0 → Fin 2) :
    source p w U.spectrum U.seed ψ u (region x) k 0 = 0 := by
  let l := label U.spectrum U.seed ∘ k
  let K (i : I₃) := Φ (kernel a M (Short.outer U.spectrum l 3 i) (region (origin x)))
  let _ : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hx : Function.Injective (origin x) := fun _ _ _ => Subsingleton.elim _ _
  have hz : b • region (origin x) = region (origin x) := by
    have h₀ : region (origin x) = 0 := by
      funext i
      obtain ⟨i,j⟩ := i
      rw [show i = 0 from Subsingleton.elim ..]
      rfl
    rw [h₀,smul_zero]
  have hstep (j : Fin r) :
      Φ (kernel a M (Fin.cons (Smooth.neutral p w j) l : Fin 1 → Label s) (region (origin x))) =
        b^(-(3:ℝ)) • ∑ i : I₃, (T₀ * E₀) i j * K i := by
    let N := Smooth.neutral p w j
    have h := Smooth.kernel_dilation a M U.prepared.available (Fin.cons N l : Fin 1 → Label s)
      (show region (origin x) ∈ separated 1 from hx)
    have ha : (fun i => ((Fin.cons N l : Fin 1 → Label s) i).advance) =
        (Fin.cons N.advance l : Fin 1 → Label s) := by
      funext i
      rw [show i = 0 from Subsingleton.elim ..]
      rfl
    rw [hz,ha] at h
    change Φ (kernel a M (Fin.cons N l : Fin 1 → Label s) (region (origin x))) = _
    rw [h,Short.head_change a M U.spectrum l U.prepared.available hx N.advance
      (show (3:ℝ) ≤ 3 from le_rfl),map_sum,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul Φ,← smul_mul_assoc]
    exact congrArg (· * K i) (advance_entry p w U (ψ := ψ) i j)
  let D := source p w U.spectrum U.seed ψ u (region x) k 0
  have hd : D = b^(-(3:ℝ)) • D := by
    conv_lhs => unfold D; rw [source_read]
    change (∑ j, u j *
      Φ (kernel a M (Fin.cons (Smooth.neutral p w j) l : Fin 1 → Label s) (region (origin x)))) = _
    simp only [hstep,mul_smul_comm,← smul_sum]
    refine congrArg (b^(-(3:ℝ)) • ·) ?_
    have hv := static w U hu
    rw [Matrix.mulVec_mulVec] at hv
    have hh : K ⬝ᵥ ((T₀ * E₀) *ᵥ u) = K ⬝ᵥ (E₀ *ᵥ u) := congrArg _ hv
    unfold D
    rw [source_zero p w ψ u U hx]
    rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec] at hh
    simp only [Matrix.vecMul,dotProduct] at hh
    convert hh using 1 <;> apply sum_congr rfl <;> intro j _ <;>
      rw [mul_comm] <;> refine congrArg (· * u j) (sum_congr rfl fun i _ => ?_) <;> exact mul_comm _ _
  have hb := Smooth.base_one v
  have ht : b^(-(3:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)
  have h₀ : (1 - b^(-(3:ℝ))) • D = 0 := by rw [sub_smul,one_smul,← hd,sub_self]
  exact (smul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr ht.ne')

theorem vacant_any (x : Cloud 0) (k : Fin 0 → Fin 2) (y : Vector) :
    source p w U.spectrum U.seed ψ u (region x) k y = 0 := by
  have hx : front 0 (region x) ∈ separated 1 := fun _ _ _ => Subsingleton.elim _ _
  have ht := source_translate p w U ψ u hx k y
  rw [add_zero,show Smooth.translateReal y (region x) = region x from Subsingleton.elim ..] at ht
  exact ht.trans (vacant p w U hu x k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
