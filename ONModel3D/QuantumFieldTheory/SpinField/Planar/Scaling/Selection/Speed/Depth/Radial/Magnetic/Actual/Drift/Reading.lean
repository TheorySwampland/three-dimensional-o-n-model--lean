module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two posterior readings on the common parent panel.
Only the defect of the parent law survives in the main term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}


theorem three {a b x y E : ℝ} (ha : |a-x| ≤ E) (hb : |b-y| ≤ E)
    (h : |x-y| ≤ E) : |a-b| ≤ 3*E := by
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,h,abs_sub_le a x b,abs_sub_le x y b]

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem Stable.read (hw : Frame l L R S q hκ hc hν η)
    (g : Tame l R q (following q) U) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hr : Rough l L R (following q) V)
    (h : Stable 1 l L R (following q) c V) (d : ℕ) :
    Stable (width m) l L R q c
      (fun s i => reading hc (positive (hw.lower s i) hκ) d (U s (x s) i).1 (V s i)) := by
  obtain ⟨j,a,_,he⟩ := hr
  obtain ⟨k,hk,h⟩ := h
  let K₀ := max k j
  have hk' : 2 ≤ K₀ := hk.trans (le_max_left ..)
  have hi := (input_two d (by omega : 0 < K₀)).trans (input_le _ _)
  obtain ⟨e,he',hg⟩ := field hw g (input d K₀) hi
  refine ⟨input d K₀,hi,fun B δ hδ => ?_⟩
  let θ := (δ+c)/2-c
  obtain ⟨ε,hε,hε'⟩ := Offset.choice d (by linarith : 0 < δ+c)
  have ht := Offset.charge (wider B) (3*d) (tariff m d) (tariff_nonneg ..)
    (by unfold θ; linarith : (ε-c)+d*ε < θ)
  filter_upwards [h (wider B) (ε-c) (by linarith only [hε.1]),he B,hg B ε hε.1,hx,hw.step,
    hw.time B,hw.capacity d B,hw.error d K₀ a B 0 hk' he' θ,hw.top.eventually ht,
    hw.top.eventually (gain_later 3 (by unfold θ; linarith : θ < δ)),
    hw.top.eventually_ge_atTop (m+34),hw.top.eventually_ge_atTop (span d)]
    with s hs hR hH hx hs' ht hS herr hb hsum hm hd i hi'
  have hB : B ≤ wider B := by unfold wider; omega
  have hf := (hs i (hi'.mono hB)).mono (le_max_left k j) le_rfl le_rfl le_rfl
  have h₀ := (hs' i (ht i hi')).1
  have hh := hH _ hx i hi'
  have hp : Update.Dual.Priced (q s (i+1)) K₀ a (gain 1 (L s)) (V s i) := by
    intro N hN f
    exact (hR _ hi' N hN f).trans (mul_le_mul_of_nonneg_left
      (normAt_mono _ (le_max_right k j) f) (mul_nonneg (Offset.gain_pos ..).le (by positivity)))
  intro n hn v hv hi hzero f T htest
  let M := after m d n (L s)
  obtain ⟨hmargin,hM⟩ := margin m n d (L s)
  have hupper : M ≤ room (wider B) (L s) := after_bound hm hd hn
  have h₁ : Translate.Margin d n M :=
    ⟨by have := hmargin.1; unfold M; omega,fun hu =>
      (Nat.mul_le_mul_left _ (Nat.le_add_left n m)).trans (hmargin.2 hu)⟩
  have hn' : n ≤ M := (Nat.le_add_right _ _).trans h₁.1
  have hu := (covers hS hv hupper).1
  have hz := (covers hS (origin _) hupper).1
  have hq := positive (hw.lower s i) hκ
  have hz' := positive (hw.lower s (i+1)) hκ
  have h₃ := herr i hi' (V s i) (U s (x s) i).1 hp (hh.mono le_rfl le_rfl (gain_mono hε.2 _)) hv ⟨hM,hupper⟩ h₁ hn' hi hu f (below ..) htest
  have h₄ := herr i hi' (V s i) (U s (x s) i).1 hp (hh.mono le_rfl le_rfl (gain_mono hε.2 _)) (origin _) ⟨hM,hupper⟩ h₁ hn' (by rwa [smul_zero]) hz f (below ..) htest
  simp only [smul_zero,one_pow,one_mul] at h₃ h₄
  have h₅ := Update.Ring.posterior_price hc hq hz' h₀.homogeneous h₀.push (by omega : 0 < K₀)
    he' (Offset.gain_pos ..) hh hn' f
  have h₆ := hf.one hupper (box_subset (spread_mono hB _) hv) hu hz
    (h₅.trans (mul_le_mul (rough_bound m d M (Offset.gain_pos ..)) htest (normAt_nonneg ..)
      ((Update.Ring.rough_nonneg m d M (Offset.gain_pos ..)).trans (rough_bound m d M (Offset.gain_pos ..)))))
  have hT := (normAt_nonneg ..).trans htest
  refine le_trans (three h₃ h₄ (h₆.trans ?_)) ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hb _ hupper) hT)
    rw [gain_add,← gain_pow]
    ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsum hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
