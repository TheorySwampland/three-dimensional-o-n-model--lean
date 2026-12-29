module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tail.Short
import Mathlib.Tactic.Ring

/-! Uniform first moment of an entire cutoff increment against
the true central prediction. The parent width and all coefficients
may be chosen after the numerical loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

structure Marker (ν : State) (l : ℕ) (G : Observable) (M : ℝ) : Prop where
  continuous : Continuous G
  support : DependsOn G (box l : Set Site)
  bound : ∀ σ, |G σ| ≤ 1
  predict : ∀ R, l ≤ R → prediction G R ≤ M * (leg ν R / leg ν l)

variable {ν : State} {α C H M z d W : ℝ} {l m n : ℕ} {i : Site}
    {F G : Observable}

def Estimate (ν : State) (α M P : ℝ) : Prop :=
  ∀ {l m n : ℕ} {i : Site} {z d W : ℝ} {F G : Observable} {w : Site → ℝ},
    1 ≤ l → 1 ≤ m → |Stair.multiplier ν m l z| ≤ 2 → n < width m → i ∈ box m →
    gap 0 i + (n+1)/100 ≤ m → Remainder ν α l F d → Marker ν l G M →
    0 ≤ W → (∀ j ∈ shell m i n, |w j| ≤ (W/(width m:ℝ)^3)/((n:ℝ)+1)) →
    |z| * (∫ σ, |cell l (visible l n F) i σ| * |band l m i n w z G σ|
      ∂(freeCube (reference (combine m l))).toMeasure) ≤
      P * W * d * cost α n / width m

theorem estimate (hH : 0 < H) (hp : Pin H) (g : Growth ν α C) (M : ℝ) :
    ∃ P ≥ (0:ℝ), Estimate ν α M P := by
  obtain ⟨A,hA,hc⟩ := shell_count
  let B := A * rate C * H
  let D := H * (H + pairRate C H M * A) * Real.sqrt (rate C)
  have hr := rate_nonneg C
  have hA₀ := zero_le_one.trans hA
  refine ⟨max B D, (show 0 ≤ B by unfold B; positivity).trans (le_max_left _ _),?_⟩
  intro l m n i z d W F G w hl hm hz hn hi hu hf hg hW hw
  have hd : 0 ≤ d := (integral_nonneg fun _ => abs_nonneg _).trans hf.mean
  have lemax {K : ℝ} (hK : K ≤ max B D) :
      K * W * d * cost α n / width m ≤ max B D * W * d * cost α n / width m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hW) hd)
      (cost_nonneg α n)) (Nat.cast_nonneg _)
  rcases lt_or_ge n 1499 with hx|hx
  · rw [visible,ite_eq_left hx]
    have hb := short_shell g hl hz hx (freeCube (reference (combine m l))).toMeasure
      (cell l F i) (cell l G) w (cell_continuous l hf.continuous i)
      (fun j _ => cell_continuous l hg.continuous j)
      (hf.local_mean hH hp hm hi) (fun _ _ => hg.bound _) hW hw (hc m i n).1
    refine hb.trans (le_trans (le_of_eq ?_) (lemax (le_max_left B D)))
    unfold B
    ring
  have hb := hf.band_bound hH hp g hl hm hz hx hn hi hu hg.continuous hg.support hg.bound
    hg.predict hW hw hA₀ (hc m i n).2
  refine hb.trans (le_trans (le_of_eq ?_) (lemax (le_max_right B D)))
  rw [cost,ite_eq_right (not_lt.mpr hx)]
  unfold D
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
