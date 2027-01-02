module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common head cancels. The magnetic projections of two
successive full-sector representatives differ by a single explicit
price proportional to the net size at the new scale. -/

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

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Reservoir (Charts)
open Cap.Filtered (real)
open Cap.Pass (coefficient)
open Cap.Survey (value)

variable [TopologicalSpace.SeparableSpace H]
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] {U : Motion H}
    {q l R δ : ℝ} {n : ℕ} {y w w' : H}

local notation "J" => UniqueCFT.Modular.modularConjugation (UniqueCFT.Modular.standard u v)
local notation "F" => (fun x => Survey.value M Ω κ (2*s) E T D x - Survey.value M Ω κ s E T L x)

def factor (δ s : ℝ) := δ * Boundary.multiplier 40 40 / s

theorem checked (m : Mesh.Input M Ω) (d : Frame M Ω κ (2*s) D E T B)
    (e : Frame M Ω κ s L E T B) (hW : Boundary.Net (frontier E) s W) (hw : W.card * s ≤ δ)
    (f : Charts M Ω U K q) (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hl : 0 < l) (hi : ∀ p ∈ closure T, M (ball p l) ≤ B) (he : T.Nonempty)
    (hA : 0 ≤ A) (hs' : 100*s ≤ l) (g : Local M Ω n s R A)
    (h : ∀ N X Y, Section.Cut V E (2*s) s N X Y → Dyadic.Small n s R N X Y) :
    Checks u v K F (factor δ s * rate A q l s) (factor δ s * (2*coefficient A s)) := by
  intro y hy x z c hz hx
  have hs := e.step
  have hm : min (2*s) s = s := min_eq_right (by linarith only [hs])
  have ha := nonneg hA hl hs q
  have hp := Pass.positive hA s
  have hc := local_rate f hb hk hl hi he hA hs hs' g h hy c hz hx
  have ht := compare m d e hz hx le_rfl (by linarith only [hs])
    (W := W) (by rwa [hm]) (A := δ) (by rwa [hm]) (by positivity) hc
  rw [hm] at ht
  refine ((le_div_iff₀ hs).mpr ht).trans_eq ?_
  unfold factor
  ring

theorem adjacent (m : Mesh.Input M Ω) (d : Frame M Ω κ (2*s) D E T B)
    (e : Frame M Ω κ s L E T B) (hW : Boundary.Net (frontier E) s W) (hw : W.card * s ≤ δ)
    (f : Charts M Ω U K q) (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hl : 0 < l) (hi : ∀ p ∈ closure T, M (ball p l) ≤ B) (he : T.Nonempty)
    (hA : 0 ≤ A) (hs' : 100*s ≤ l) (g : Local M Ω n s R A)
    (h : ∀ N X Y, Section.Cut V E (2*s) s N X Y → Dyadic.Small n s R N X Y)
    {P Q R₀ : VonNeumannAlgebra H}
    (h₁ : Subchart.Reads u v M κ (2*s) E T D P Q R₀ w)
    (h₂ : Subchart.Reads u v M κ s E T L P Q R₀ w') :
    ‖K.starProjection w - K.starProjection w'‖ ≤ factor δ s * rate A q l s := by
  have hs := e.step
  have hδ : 0 ≤ δ := (mul_nonneg (Nat.cast_nonneg _) hs.le).trans hw
  have hm := Boundary.multiplier_pos 40 40
  have ha : 0 ≤ factor δ s := by unfold factor; positivity
  have hg : Represents u v F (w-w') := by
    refine ⟨(LinearMap.range (Row.quarter u v)).topologicalClosure.sub_mem
      h₁.actual.in_range h₂.actual.in_range,fun x z hp hx => ?_⟩
    obtain ⟨a,ha⟩ := d.measure hx hp
    obtain ⟨b,hb⟩ := e.measure hx hp
    rw [Survey.eq ha,Survey.eq hb,inner_sub_left,h₁.read _ _ hp hx _ ha,
      h₂.read _ _ hp hx _ hb,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    ring
  rw [← map_sub]
  exact (checked m d e hW hw f hb hk hl hi he hA hs' g h).bound m.unit
    (mul_nonneg ha (nonneg hA hl hs q)) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
