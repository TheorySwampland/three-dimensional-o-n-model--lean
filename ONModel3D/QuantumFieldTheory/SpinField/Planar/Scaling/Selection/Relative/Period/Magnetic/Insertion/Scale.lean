module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Source
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A neutral velocity with zero rate transforms under arbitrary dilations with degree three. The magnetic legs retain their own units. -/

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

open Smooth (positions)
open Ward (flow flow_fixed dilation_scale)
open Letter.Period.Magnetic.Short.Free (Fields)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

local notation "W" => labels p w (label U.spectrum U.seed)
local notation "φ" => lower a M ψ
local notation "Φ" => Pair.jetRead a M φ

theorem scaled_source (x : Region q) (k : Fin q → Fin 2) (y : Vector) (c : Jet ℂ n) :
    mixed a M W φ (q+1) (front y x)
      (Fin.cons (pad r n u) (fun i => spin r n (Pi.single (k i) c))) =
      c^q * source p w U.spectrum U.seed ψ u x k y := by
  let l (i : Fin q) : Fin r ⊕ Fin 2 := .inr (k i)
  rw [← incoming_extend,Mixed.sum_insert p W (fun _ => rfl),source_read,
    sum_eq_single_of_mem l (mem_univ _)]
  · have h (i : Fin q) : spin r n (Pi.single (k i) c) (l i) = c := Pi.single_eq_same _ _
    simp only [h,prod_const,card_univ,Fintype.card_fin,mul_sum,mul_assoc]
    rfl
  intro j _ hj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  have hz : spin r n (Pi.single (k i) c) (j i) = 0 := by
    cases he : j i with
    | inl l => rfl
    | inr v => exact Pi.single_eq_of_ne (show v ≠ k i from fun h => hi (he.trans (congrArg Sum.inr h))) _
  rw [prod_eq_zero (mem_univ i) hz]
  simp

variable (hu : Moves a M w ψ u) (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
include hu hl

set_option maxHeartbeats 700000 in
theorem source_scale {x : Region (q+1)} {y : Vector} (hx : front y x ∈ separated (q+2))
    (k : Fin (q+1) → Fin 2) (s₀ : ℝ) :
    source p w U.spectrum U.seed ψ u (Real.exp s₀ • x) k (Real.exp s₀ • y) =
      Real.exp (-(3*s₀)) • (Φ (U.charge M (Real.exp (-s₀)))^(q+1) *
        source p w U.spectrum U.seed ψ u x k y) := by
  let D := Mixed.generator w U.ratio φ
  let c (i : Fin (q+1)) := color r n (k i)
  let C : Fin (q+2) → (Fin r ⊕ Fin 2) → Jet ℂ n := Fin.cons (pad r n u) c
  have hv : D (pad r n u) = 0 := by
    unfold D
    rw [Mixed.generator,both_pad,velocity_rate hu,map_zero]
  let a₀ := Real.exp (3*s₀) • Φ (U.charge M (Real.exp (-s₀)))
  have he : flow D s₀ ∘ C = Fin.cons (pad r n u)
      (fun i => spin r n (Pi.single (k i) a₀)) := by
    funext i
    exact Fin.cases (flow_fixed hv s₀) (fun i => column_scale (w := w) («φ» := φ) U.prepared s₀ (k i)) i
  have hf : Real.exp s₀ • front y x = front (Real.exp s₀ • y) (Real.exp s₀ • x) := by
    funext i
    obtain ⟨i,j⟩ := i
    exact Fin.cases rfl (fun _ => rfl) i
  have h := dilation_scale (hl q) (fun _ hy => joint_at a M W φ U.prepared.available
    (region_separated (q := q+2) ▸ hy)) (x := front y x) ((region_separated (q := q+2)).symm ▸ hx) C s₀
  change mixed a M W φ _ _ C = _ at h
  rw [hf,he,scaled_source p w U (ψ := ψ) _ k, Fintype.card_fin] at h
  unfold source
  rw [incoming_extend]
  refine h.trans ?_
  unfold a₀
  rw [smul_pow,smul_mul_assoc,smul_smul,← Real.exp_natCast_mul,← Real.exp_add,
    show -(3*((q+2:ℕ):ℝ))*s₀ + ((q+1:ℕ):ℝ)*(3*s₀) = -(3*s₀) by push_cast; ring]
  rfl

theorem scaled_at {x : Region (q+1)} {y : Vector} (hx : front y x ∈ separated (q+2))
    (k : Fin (q+1) → Fin 2) (d : Spacing) :
    d.val^3 • (Φ (U.charge M d.val)^(q+1) *
      source p w U.spectrum U.seed ψ u (d.val • x) k (d.val • y)) =
      source p w U.spectrum U.seed ψ u x k y := by
  have h := source_scale p w U hu hl hx k (Real.log d.val)
  have he : Real.exp (3 * Real.log d.val) = d.val ^ 3 := by
    simpa only [Nat.cast_ofNat,Real.exp_log d.property] using
      Real.exp_natCast_mul 3 (Real.log d.val)
  rw [Real.exp_log d.property,Real.exp_neg,he,Real.exp_neg,Real.exp_log d.property] at h
  rw [h,mul_smul_comm,smul_inv_smul₀ (pow_ne_zero _ d.property.ne'),
    mul_left_comm,← mul_assoc,← mul_pow,← map_mul,U.charge_inv M _ d.property,map_one,one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
