module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price a single pair of meshes using a net at the finer
scale only. This allows a terminal arc to pay in proportion to its
own length, even when that length tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open Set Metric
open UniqueCFT.Modular (Cyclic)
open Refined.Cell (tile index Resolves algebra anchor envelope wide sheets Fine)
open Refined.Valuation (Grid edge_sub)
open Refined.Refinement (live mem_live forget lift Extends joined Length left right Ignores)
open Refined.Section (Radials Lines distance radial_grid)
open Twist.Subchart (Frame)
open Cap.Signal (mix)
open Cap.Window (Measurement)
open scoped InnerProductSpace

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {T E : Set ℂ} {D : ι → Set ℂ} {L : η → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x z : Bool → H} {Ω : H} {a b r κ s A : ℝ}
    {f : Bool → Finset (Finset ι) → ℝ} {g : Bool → Finset (Finset η) → ℝ}
    {B : VonNeumannAlgebra H} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {W : Finset ℂ} {c : Bool → ℝ}

local notation "V" => envelope κ
local notation "D₀" => Sum.elim D L
local notation "A₀" => algebra M V D₀
local notation "I₀" => index V D₀

theorem compare [TopologicalSpace.SeparableSpace H]
    (m : Mesh.Input M Ω) (d : Frame M Ω κ a D E T B)
    (e : Frame M Ω κ b L E T B) (hp : ∀ i, Quarter.Pairs u v (x i) (z i) 1)
    (hx : ∀ i, ‖x i‖ = 1) (ha : a ≤ 2*b) (hb : b ≤ 2*a)
    (hk : Boundary.Net (frontier E) (min a b) W) (hw : W.card * min a b ≤ A)
    (hr : 0 ≤ r) (hc : Signal.Rate c M x Ω V E T a b r) :
    |∑ i, c i * (Survey.value M Ω κ a E T D (x i) -
      Survey.value M Ω κ b E T L (x i))| * min a b ≤ A * Boundary.multiplier 40 40 * r := by
  choose f hf using fun i => d.measure (hx i) (hp i)
  choose g hg using fun i => e.measure (hx i) (hp i)
  obtain ⟨l,ht,hi⟩ := join m d e hp hx
  let P := left D κ a η
  let Q := right L κ b ι
  have w := joined d.chart e.chart
  have j : Extends M V D D₀ Sum.inl := ⟨d.chart,w,fun _ => rfl⟩
  have k : Extends M V L D₀ Sum.inr := ⟨e.chart,w,fun _ => rfl⟩
  have hP := Boundary.position j d.ratio d.step d.fine
  have hQ := Boundary.position k e.ratio e.step e.fine
  have h₁ : Lines V D₀ E a b P := radial_grid j d.radial d.step (.inl rfl)
  have h₂ : Lines V D₀ E a b Q := radial_grid k e.radial e.step (.inr rfl)
  have hm : distance a b ≤ 3*(a/8) := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  have hn : distance a b ≤ 3*(b/8) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
  have h₃ : ∀ i j, P.separated i j → Cell.apart (tile V D₀) (distance a b) i j :=
    fun _ _ h => j.apart hm _ _ (d.gap _ _ h)
  have h₄ : ∀ i j, Q.separated i j → Cell.apart (tile V D₀) (distance a b) i j :=
    fun _ _ h => k.apart hn _ _ (e.gap _ _ h)
  have he := j.resolves d.disk
  have hv := j.resolves d.belt
  have h₅ := hc.localized w hv ht he d.margin hP (le_max_left ..) (j.finer d.fine) h₄ h₁ h₂
  have h₆ := hc.localized w hv ht he e.margin hQ (le_max_right ..) (k.finer e.fine) h₃ h₂ h₁
  refine Refinement.price _ _ _ _ (restricted_position hP T) (restricted_position hQ T) ha hb
    he.opened _ (fun _ h => he.mem (Cell.anchor_mem (mem_live.mp (alive h)))) hk hw
    (Signal.support c hi) hr h₅ h₆ ?_
  have h₇ (i : Bool) := Restricted.transfer j d.belt d.disk (hf i).tested (ht i) (hf i).support
    (hi i) d.gap (j.apart hm)
  have h₈ (i : Bool) := Restricted.transfer k e.belt e.disk (hg i).tested (ht i) (hg i).support
    (hi i) e.gap (k.apart hn)
  simp_rw [fun i => Survey.eq (hf i),fun i => Survey.eq (hg i),mul_sub]
  rw [Finset.sum_sub_distrib]
  unfold Window.read Cell.sheets
  conv_lhs => rhs; lhs; arg 2; ext i; rw [h₇ i]
  conv_lhs => rhs; rhs; arg 2; ext i; rw [h₈ i]
  rw [← Signal.scaled,← Signal.scaled]
  change 2 * (Valuation.edge (P.energy (mix c l)) _ / 2 -
      Valuation.edge (Q.energy (mix c l)) _ / 2) =
    Valuation.edge (Q.project (P.energy (mix c l))) (I₀ E) -
      Valuation.edge (P.project (Q.energy (mix c l))) (I₀ E)
  conv_rhs => rw [← Pi.sub_apply,← edge_sub,← P.compare Q,edge_sub,Pi.sub_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
