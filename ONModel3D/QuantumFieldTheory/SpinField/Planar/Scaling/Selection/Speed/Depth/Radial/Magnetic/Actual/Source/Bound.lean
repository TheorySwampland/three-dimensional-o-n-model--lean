module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Sup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! A layer estimate on a Hilbert vector is preserved under addition.
The difference of two removed evolutions is an exact sum of ordinary
transports, one for the initial difference and one for each removal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Existence of a series of layers realizing this estimate. -/
def Bound (p : Letters A) (k : ℕ) (d D : ℝ) (X : Hilbert p) : Prop :=
  ∃ w, Decays p (2*k) d D w ∧ summed p w = X

namespace Bound

variable {p : Letters A} {k k' : ℕ} {d d' D D' : ℝ} {X Y : Hilbert p}

theorem nonneg (h : Bound p k d D X) : 0 ≤ D := by
  obtain ⟨_,hw,_⟩ := h
  exact hw.nonneg

theorem mono (h : Bound p k d D X) (hk : k' ≤ k) (hd : d' ≤ d) (hD : D ≤ D') :
    Bound p k' d' D' X := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono (by omega) hd hD,rfl⟩

theorem word {r : ℕ} {f : Word A r → ℝ}
    (hf : lpNorm ((Hilbert.tests p).expand (box r) f) (2*k:ℕ) p.toMeasure ≤ D) :
    Bound p k d (exp (d*r)*D) ((Hilbert.tests p).expand (box r) f) := by
  refine ⟨lone r f,?_,lone_summed p r f⟩
  have he : (fun l : ℕ => exp (d*(l:ℝ))*layer_size p (2*k) (lone r f) l) = fun l =>
      if l = r then exp (d*r)*lpNorm ((Hilbert.tests p).expand (box r) f) (2*k:ℕ) p.toMeasure else 0 := by
    funext l
    rw [lone_size]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  have hs := hasSum_ite_eq r
    (exp (d*r)*lpNorm ((Hilbert.tests p).expand (box r) f) (2*k:ℕ) p.toMeasure)
  refine ⟨he ▸ hs.summable,?_⟩
  rw [he,hs.tsum_eq]
  exact mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le

theorem sum (hk : 1 ≤ k) (hd : 0 < d) {I : Type} {S : Finset I} {F : I → Hilbert p}
    {U : I → ℝ} (hf : ∀ i ∈ S, Bound p k d (U i) (F i)) :
    Bound p k d (∑ i ∈ S, U i) (∑ i ∈ S, F i) := by
  unfold Bound at hf
  choose! w hw using hf
  refine ⟨∑ i ∈ S, w i,Decays.sum (fun i hi => (hw i hi).1) (by omega),?_⟩
  rw [summed_sum (fun i hi => (hw i hi).1) hd hk]
  exact sum_congr rfl fun i hi => (hw i hi).2

theorem add (hX : Bound p k d D X) (hY : Bound p k d D' Y) (hk : 1 ≤ k) (hd : 0 < d) :
    Bound p k d (D+D') (X+Y) := by
  have h (i : Fin 2) (_ : i ∈ univ) :
      Bound p k d (if i = 0 then D else D') (if i = 0 then X else Y) := by
    split_ifs
    · exact hX
    · exact hY
  simpa [Fin.sum_univ_two] using sum hk hd h

theorem scale (h : Bound p k d D X) (c : ℝ) : Bound p k d (|c| * D) (c • X) := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨c • w,hw.scale c,summed_scale w c⟩

end Bound

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

variable {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}

theorem difference {a j : ℕ} (haj : a ≤ j) (X Y : Hilbert (q a)) (b b' : ℕ → E) :
    h.run Λ a X b j = h.run Λ a Y b' j +
      (h.run Λ a (X-Y) 0 j + ∑ i ∈ Ico a j, h.run Λ (i+1) (h.next i (Λ i (b' i-b i))) 0 j) := by
  induction j, haj using Nat.le_induction with
  | base => simp only [h.run_start,Ico_self,sum_empty,add_zero]; abel
  | succ j hj ih =>
    rw [h.run_step hj,h.run_step hj,h.run_step hj,sum_Ico_succ_top hj,h.run_start,ih]
    have he : ∑ i ∈ Ico a j, h.run Λ (i+1) (h.next i (Λ i (b' i-b i))) 0 (j+1) =
        h.next j (∑ i ∈ Ico a j, h.run Λ (i+1) (h.next i (Λ i (b' i-b i))) 0 j) := by
      rw [map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [h.run_step (mem_Ico.mp hi).2,Pi.zero_apply,map_zero,sub_zero]
    rw [he,Pi.zero_apply,map_zero,sub_zero]
    simp only [map_add,map_sub]
    abel

/-- A first column of a transported template with no preceding steps. -/
theorem first {k i : ℕ} {d D : ℝ} (hk : 1 ≤ k) (hd : 0 < d) (x : E)
    {b : ℕ → E} (hb : b i = 0)
    (hX : Decays (q (i+1)) (2*k) d D
      (canon (h.reported (i+1)).entries_pos (h.run Λ i (Λ i x) b (i+1)))) :
    Bound (q (i+1)) k d D (h.next i (Λ i x)) := by
  rw [h.run_step le_rfl,h.run_start,hb,map_zero,sub_zero] at hX
  exact ⟨_,hX,(canon_hasSum _ _ hd (by omega) hX).tsum_eq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
