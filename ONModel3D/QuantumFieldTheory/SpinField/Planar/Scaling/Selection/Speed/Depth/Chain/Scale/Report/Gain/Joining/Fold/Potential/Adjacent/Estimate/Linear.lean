module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Coefficient
import Mathlib.Tactic.Positivity

/-! Obtain a complete test norm comparison in each unit basis direction of the same measured forward substitution. Sum the entire adjacent comparison in the actual orthonormal basis, including the derivative of the parameter change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open WordJet PowerSeries
open Actual.Ancestor
open Actual.Reverse (Test)
open Actual.Overlap

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

open Actual.Overlap.Neighbor (index panel turn reset)
open Actual.Overlap (Pushed)
open Actual.Ancestor.Shift.Scale (Rapid radius)
open Residual (on_slice scale_slice time_limit)
open Actual.Reverse (Cost)
open Actual.Update (average)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)

local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "G₁" => left p j x y n
local notation "G₂" => right p j x y n
local notation "L₀" => law p j

variable {α : ℕ → ℝ} {K : ℕ}

open Evaluation (covariance field reading rawRow firstSample secondSample velocity)
open Actual.Reverse (lift)
open Center (observe)
open Exact (Local)
open Actual.Update (Layers)

local notation "u₁" => first p d j x y n
local notation "u₂" => second p d j x y n
local notation "ξ₀" => coefficient p j x
local notation "Z₀" => (fun s => q₂ (s,0))

open Exact (Local)
open Residual (absorb_nat)
variable {U V : Time → Layers A} {C : ℕ}

open Actual.Overlap.Interpolation (uniform price)
open Evaluation (position velocity_scale formal)
open WordJet (Direction)
local notation "ι₁" => fun s => (min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "ι₂" => fun s => (min_le_right (S (j s)) (S (Neighbor.next j s)))

section

open WordJet.Refine WordJet.Shield

theorem test_price {X : Direction} {k : ℕ} {δ ε : ℝ}
    (h : ∀ i ≤ k, |coeff i X| ≤ δ) (ht : ((k+1:ℕ):ℝ)*δ ≤ ε) :
    testNorm k 1 X ≤ ε := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine (sum_le_card_nsmul _ _ δ (fun i hi => h i (mem_range_succ_iff.mp hi))).trans ?_
  rw [card_range,nsmul_eq_mul]
  exact ht

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem basis [l.NeBot] (hp : p.Certified) (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F)
    (ha : PositiveScale l α) (hfast : Rapid l α y)
    (hroom : window y =o[l] fun s => (lower α s:ℝ))
    (k C M : ℕ) (i : I) :
    ∀ᶠ s in l, ∀ a ≤ radius α C s, ∀ h : a ≤ S₀ s, ∀ {u b : ℕ} (hu : u ≤ a) (hb : b ≤ a),
      window α s^2 ≤ (u:ℝ) → window α s^2 ≤ (b:ℝ) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ f : Test A a, (∀ z, |f z| ≤ 1) →
        testNorm k 1 (error p d (j s) (h.trans (π₁ s)) (h.trans (π₂ s)) hu hb f x (B i)) ≤
          α s^M := by
  let K := 16*k+2
  let n := K+29
  have he := at_nodes p d hp hj hj' hy hr hr' hpush ha hfast hroom (le_refl n) i C
    (K := K)
  have h₀ := (eventually_all_finset (range (k+1))).mpr fun r hr₀ =>
    payment hy ha hfast (by have := mem_range_succ_iff.mp hr₀; unfold K; omega : 16*r+1 < K)
      (2*n) (M+1)
  filter_upwards [he,h₀,hy.pos,Lattice.absorb ha (k+1:ℕ) M] with s he h₀ hp ht a ha h u b hu hb
    hu' hb' x hx f hf
  refine test_price (fun r hr₀ => ?_) ht
  exact coefficient_bound p d i x hp (by unfold n K; omega : k < n) hr₀
    (he x hx) (h₀ r (mem_range_succ_iff.mpr hr₀)) h ha hu hb hu' hb' f hf

end

section

open scoped RealInnerProductSpace

theorem pull_linear (T : FormalMultilinearSeries ℝ X X) (u : I → X → Direction) (x ξ : X) :
    Lag.pull B.toBasis T u x ξ =
      ∑ i, PowerSeries.C ⟪B i,ξ⟫ * Lag.pull B.toBasis T u x (B i) := by
  let L : X →+ Direction := AddMonoidHom.mk' (Lag.pull B.toBasis T u x)
    (Lag.pull_add B.toBasis T u x)
  have h : ∑ i, ⟪B i,ξ⟫ • B i = ξ := by simpa only [B.repr_apply_apply] using B.sum_repr ξ
  have he := congrArg L h
  rw [map_sum] at he
  exact he.symm.trans (sum_congr rfl fun i _ => Lag.pull_smul B.toBasis T u x (B i) _)

theorem error_sum (s : ℕ) (h : a ≤ S s) (h' : a ≤ S (s+1)) (hu : u ≤ a) (hb : b ≤ a)
    (f : Test A a) (x ξ : X) :
    error p d s h h' hu hb f x ξ =
      ∑ i, PowerSeries.C ⟪B i,ξ⟫ * error p d s h h' hu hb f x (B i) := by
  have hv : ∀ s x n i, d.columnAt ξ s x n i =
      ∑ b, ⟪B b,ξ⟫ • d.columnAt (B b) s x n i := by
    intro s x n i
    simp only [d.columnAt_basis]
    exact d.field_apply s x n i ξ
  rw [error,Insert.after_sum (fun i => ⟪B i,ξ⟫) (fun i => d.columnAt (B i)) hv,
    pull_linear,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (mul_sub ..).symm

set_option maxHeartbeats 1800000 in
theorem arbitrary [l.NeBot] (hp : p.Certified) (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F)
    (ha : PositiveScale l α) (hfast : Rapid l α y)
    (hroom : window y =o[l] fun s => (lower α s:ℝ))
    (k C M : ℕ) :
    ∀ᶠ s in l, ∀ a ≤ radius α C s, ∀ h : a ≤ S₀ s, ∀ {u b : ℕ} (hu : u ≤ a) (hb : b ≤ a),
      window α s^2 ≤ (u:ℝ) → window α s^2 ≤ (b:ℝ) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ ξ : X, ‖ξ‖ ≤ 1 → ∀ f : Test A a, (∀ z, |f z| ≤ 1) →
        testNorm k 1 (error p d (j s) (h.trans (π₁ s)) (h.trans (π₂ s)) hu hb f x ξ) ≤
          α s^M := by
  have h := eventually_all.mpr (basis p d hp hj hj' hy hr hr' hpush ha hfast hroom k C (M+1))
  filter_upwards [h,Lattice.absorb ha (Fintype.card I) M] with s hs hδ a ha h u b hu hb
    hu' hb' x hx ξ hξ f hf
  have hc (i : I) : |⟪B i,ξ⟫| ≤ 1 := by
    have ht := abs_real_inner_le_norm (B i) ξ
    rw [B.orthonormal.norm_eq_one i,one_mul] at ht
    exact ht.trans hξ
  rw [error_sum]
  exact (Insert.sum_price (fun i => ⟪B i,ξ⟫) hc
    (fun i => hs i a ha h hu hb hu' hb' x hx f hf)).trans hδ

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
