module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Scale
import Mathlib.Tactic.Positivity

/-! The finite weighted field is advanced by the same linear marked source in every layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}


open Actual.Polynomial (Converges)
open Exact (Local Normal Paired Evolves term total)
open Actual.Stream (fieldError)
open Actual.Overlap (Setting)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean_decays)
open Actual.Update.Ring (input)
variable {I : Type} [Fintype I] {Z : I → Time → Layers A} {a : I → ℕ → ℝ}
open Actual.Update.Power (centralMap center)
open Actual.Update (vary)
open Actual.Update.Ring (input_le)

omit [Nonempty A] in
theorem forward_sum {r p : Letters A} (hp : ∀ T x, 0 < entries p T x)
    (hc : Meet.Mixing.Interior K) (H : Layers A) (V : I → Layers A) (a : I → ℝ) (d : ℕ) :
    forward hc hp r d H (∑ i, a i • V i) = ∑ i, a i • forward hc hp r d H (V i) := by
  let L : Layers A →ₗ[ℝ] Layers A :=
    { toFun := forward hc hp r d H
      map_add' := fun U W => by
        change center r (increment hc hp d H (U+W)) =
          center r (increment hc hp d H U) + center r (increment hc hp d H W)
        rw [← map_add,increment,increment,increment,← map_add]
        refine congrArg (center r) (congrArg Update.Field.increment ?_)
        funext i
        change vary hc hp i d (fun _ => H) (centralMap A m i (U+W)) =
          vary hc hp i d (fun _ => H) (centralMap A m i U) +
          vary hc hp i d (fun _ => H) (centralMap A m i W)
        rw [map_add,map_add]
      map_smul' := fun a U => Perturb.forward_smul hc hp r d H U a }
  change L (∑ i, a i • V i) = ∑ i, a i • L (V i)
  simp only [map_sum,map_smul]

theorem term_sum (hy : PositiveScale l y) (he : Screen ν δ)
    (h : ∀ᶠ s in slice l y B, Update.Ring.Step ν hc (q s) (q (after s)) δ)
    (hH : Local l y q 6 H) (hV : Local l y q n V) (hB : 0 < B) (i : ℕ) :
    ∀ᶠ s in slice l y B,
      Converges (q (after s))
        (forward hc (positive (hq s) hκ) (q (after s)) (i+1) (H s) (V s))
        (Exact.term hc hκ hq H V i s) := by
  have hk : 2 ≤ input (i+1) 2 :=
    (Nat.le_mul_of_pos_left 2 (by positivity : 0 < 2^(i+1+1))).trans (input_le _ _)
  obtain ⟨a,ha,hu⟩ := hH _ hk B hB
  obtain ⟨b,hb,hv⟩ := hV _ hk B hB
  obtain ⟨c,hc',_,_,ht⟩ := tail he m (i+1) 2 (by decide) (lt_min ha hb) one_pos
  have hy := scale_slice hy B
  filter_upwards [h,hu,hv,hy.pos,hy.zero.eventually_le_const one_pos]
    with s hs hu hv hp hl
  exact Converges.layers hc' (zeroMean_decays (by decide) (ht hc (positive (hq s) hκ)
    (positive (hq (after s)) hκ) hs
      (hu.mono le_rfl (min_le_left ..) (pow_le_one₀ hp.le hl))
      (hv.mono le_rfl (min_le_right ..) (pow_le_one₀ hp.le hl))))

theorem blend_total (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hZ : ∀ i, Local l y q n (Z i)) (hB : 0 < B)
    (a : I → ℕ → ℝ) (N : ℕ) :
    ∀ᶠ s in slice l y B,
      total hc hκ hq H (blend a Z) N s = ∑ i, a i s.1 • total hc hκ hq H (Z i) N s := by
  have ht := (eventually_all_finset (range N)).mpr fun d _ =>
    eventually_all.mpr fun i => term_sum (hq := hq) (hκ := hκ) h.positive he
      ((h.step le_rfl B hB).mono fun _ hs => hs.1) hH (hZ i) hB d
  filter_upwards [ht] with s hs
  simp only [total,smul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun d hd => ?_
  rw [Exact.term,blend,forward_sum]
  exact Converges.sum (hs d hd) (fun i => a i s.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
