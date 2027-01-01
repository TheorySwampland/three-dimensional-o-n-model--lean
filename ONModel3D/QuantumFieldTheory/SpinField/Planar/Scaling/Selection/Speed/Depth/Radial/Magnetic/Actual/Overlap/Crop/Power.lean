module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Bias
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
import Mathlib.Tactic.Abel

/-! Each coefficient of the joint update respects restriction up to a flat row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}
open MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update (Layers)
open Actual.Update.Power (Pair update)
open Actual.Update.Ring (Physical Step input span)
open Actual.Update.Dual (reading)
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Carrier (Decays)

local notation "Ω" => SpinConfiguration 2
variable {m S₀ n : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η : ℝ} {hc : Meet.Mixing.Interior K} {κ : ℝ}
    {hq : ∀ i, Lower (q i) κ} {hκ : 0 < κ} {H : Time → Layers A} {S' : ℕ → ℕ}

def piece (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (S : ℕ → ℕ) (H : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1))
    (d : ℕ) (i : Time) :=
  (Update.Power.update hc (positive (hq i) hκ) (positive (hq (after i)) hκ)
    (S i.1) d (Stream.pair (S := S) H F i)).2

set_option maxHeartbeats 1800000 in
theorem piece_flat [Nonempty A] (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (d : ℕ)
    (hf : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
      Budget (I := Time) (A := A) (slice l y B) (fun i => y i.1) q (q ∘ after)
        (S := fun i => S i.1) (fun i => Stream.pair (S := S) H F i) 7 k)
    (hy : PositiveScale l y) (hp : Physical ν η)
    (ht : ∀ B > (0:ℝ), ∀ᶠ i in slice l y B, Step ν hc (q i) (q (after i)) η)
    (hs : ∀ i, S' i ≤ S i) (hg : Wide l y S') :
    Flat l y q S' (fun i =>
      (piece hc hκ hq S H F d i).comp (lift (hs i.1)) -
      piece hc hκ hq S' H (crop hs F) d i) := by
  obtain ⟨k,hk,hf⟩ := hf
  have ha (B : ℝ) (hB : 0 < B) (b : ℕ) :
      ∃ δ > (0:ℝ), ∀ᶠ i in slice l y B, Decays (q i) b δ 1 (H i) := by
    obtain ⟨δ,hδ,h⟩ := (hf B hB).field (max b 2) (le_max_right ..)
    have hz := scale_slice hy B
    refine ⟨δ,hδ,?_⟩
    filter_upwards [h,hz.pos,hz.zero.eventually_le_const one_pos] with i h₁ h₂ h₃
    exact h₁.mono (le_max_left ..) le_rfl (pow_le_one₀ h₂.le h₃)
  have hw (B : ℝ) (hB : 0 < B) :
      ∃ a : ℕ, ∀ᶠ i in slice l y B, Update.Dual.Priced (q (after i)) k a 1 (F (after i)) := by
    obtain ⟨a,h⟩ := (hf B hB).row
    have hz := scale_slice hy B
    refine ⟨a,?_⟩
    filter_upwards [h,hz.pos,hz.zero.eventually_le_const one_pos] with i h₁ h₂ h₃
    exact (h₁.mono (pow_nonneg h₂.le _) le_rfl le_rfl (pow_le_one₀ h₂.le h₃)).bound
  let U (i : Time) := Update.average (positive (hq (after i)) hκ) (S i.1)
  have hu (B : ℝ) (_hB : 0 < B) :
      ∃ a : ℕ, ∀ᶠ i in slice l y B, Update.Dual.Priced (q (after i)) k a 1 (U i) :=
    ⟨0,.of_forall fun i => Update.Power.average_priced _ _ (by omega)⟩
  have h₁ := read (S := S) (F := fun i => F (after i)) hκ hq d k hk hy hp ht hs hg ha hw
  have h₂ := read (S := S) (F := U) hκ hq (d+1) k hk hy hp ht hs hg ha hu
  apply (h₁.add h₂ hy).congr
  intro B _
  exact .of_forall fun i => by
    have he : crop hs U i = Update.average (positive (hq (after i)) hκ) (S' i.1) :=
      LinearMap.ext (Update.Clip.average_lift _ (hs i.1))
    rw [he]
    apply LinearMap.ext
    intro f
    simp only [piece,Update.Power.update,Stream.pair,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.comp_apply,U,crop,after]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
