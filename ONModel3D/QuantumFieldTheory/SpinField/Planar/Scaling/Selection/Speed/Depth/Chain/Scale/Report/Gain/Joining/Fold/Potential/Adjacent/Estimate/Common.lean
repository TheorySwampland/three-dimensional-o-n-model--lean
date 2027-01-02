module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Panel
import Mathlib.Tactic.Positivity

/-! Obtain a common moment order uniform over the allowed exterior radii before reading any insertion. -/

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
    {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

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

theorem common [l.NeBot] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F)
    (ha : PositiveScale l α) (hp : Rapid l α y)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hk : 3 ≤ K) (hn : K+5 ≤ n) (C : ℕ) :
    ∃ k ≥ 2, ∀ᶠ s in l, ∀ a ≤ radius α C s, ∃ h : a ≤ S₀ s,
      Rows (q₂ (s,0)) k (y s^K) (average (L₀ s) (S₀ s) + G₁ s)
        (average (L₀ s) (S₀ s) + G₂ s) h := by
  have hS := Neighbor.setting p.geometry p.hh
    (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0 |> p.compare) hj hj' hy hr hr'
  obtain ⟨r,hr₀,a,hF⟩ := left_price p hj hy hr hx n
  obtain ⟨t,ht,b,hG⟩ := paired_price p hj hj' hy hr hr' hpush hx
    (by omega : 4 ≤ K+1) (by omega : K+1+4 ≤ n)
  refine ⟨max r t,hr₀.trans (le_max_left ..),?_⟩
  filter_upwards [hF,hG,hy.pos,hy.zero.eventually_le_const one_pos,
    Overlap.Interpolation.panel ha hy hp hS.panel C a,
    Overlap.Interpolation.panel ha hy hp hS.panel C b] with s hF hG hy hu h₁ h₂ N hN
  refine ⟨hN.trans h₁.1,rows (L₀ s) _ hF
    (hG.mono (by positivity) (le_max_right ..) le_rfl le_rfl)
    (by omega) (le_max_left ..) ?_ ?_⟩
  · refine le_trans ?_ (Overlap.Interpolation.restrict hy h₁.2 hN)
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hy.le hu (by decide : 1 ≤ 7)).trans_eq (pow_one _)) (by positivity)
  rw [pow_succ,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (Overlap.Interpolation.restrict hy h₂.2 hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
