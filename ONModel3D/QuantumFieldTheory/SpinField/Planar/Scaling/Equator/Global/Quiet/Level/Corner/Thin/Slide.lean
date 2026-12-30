module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Slide
import Mathlib.Tactic.Linarith

/-! Two small translations with opposite signs fit the measured upper and
lower tests into their physical windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set Real Filter MeasureTheory Metric
open StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Lower
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Isolated
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D W' D' w h K : ℝ}
    {X Y B C : Set ℂ}

theorem bottom_open (W D : ℝ) : IsOpen (Flat.bottom W D) :=
  ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem bottom_down {s : ℝ} (hw : W < W') (hs : 0 < s) (hd : s < D' - D) :
    closure (Flat.bottom W D) ⊆ down (-s) (Flat.bottom W' D') := by
  have hi : closure (Flat.bottom W D) ⊆
      {z : ℂ | (|z.re| ≤ W ∧ |z.im| ≤ D) ∧ z.im ≤ 0} :=
    closure_minimal (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2.le⟩)
      (((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)).inter
        (isClosed_le Complex.continuous_im continuous_const))
  intro z hz
  obtain ⟨⟨hx,hy⟩,hz'⟩ := hi hz
  change z + ((-s:ℝ):ℂ)*Complex.I ∈ Flat.bottom W' D'
  simp only [Flat.bottom, Flat.room, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one]
  have ht : z.im + -s < 0 := by linarith only [hz',hs]
  refine ⟨⟨hx.trans_lt hw,?_⟩,ht⟩
  rw [abs_of_neg ht]
  linarith only [neg_le_abs z.im,hy,hd]

theorem down_window (s : ℝ) (hx : IsOpen X) (hb : Bornology.IsBounded X) :
    Sweep.Window (down s X) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨(down_open s hx).measurableSet,isBounded_iff_forall_norm_le.mpr
    ⟨C+‖(s:ℂ)*Complex.I‖,fun z hz => ?_⟩⟩
  have h := norm_sub_le (z + (s:ℂ)*Complex.I) ((s:ℂ)*Complex.I)
  rw [add_sub_cancel_right] at h
  exact h.trans (add_le_add (hC _ hz) le_rfl)

theorem down_gap (s : ℝ) (h : Disjoint (closure X) (closure Y)) :
    Disjoint (closure (down s X)) (closure (down s Y)) := by
  have hc : Continuous (fun z : ℂ => z+(s:ℂ)*Complex.I) := continuous_id.add continuous_const
  exact (h.preimage _).mono (hc.closure_preimage_subset X) (hc.closure_preimage_subset Y)

theorem down_room (hy : IsOpen Y) (hb : Bornology.IsBounded X) (hxy : closure X ⊆ Y)
    (hD : D < D') :
    ∃ s : ℝ, 0 < s ∧ s < D' - D ∧ closure (down s X) ⊆ Y ∧ closure (down s X) ⊆ down (-s) Y := by
  obtain ⟨δ,hδ,ht⟩ := down_inside hy hb hxy
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (half_pos hδ) (sub_pos.mpr hD))
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  refine ⟨s,hs,hs₂,ht s hs (hs₁.trans (half_lt_self hδ)),fun z hz => ?_⟩
  apply ht (s+s) (add_pos hs hs) (by linarith only [hs₁])
  have hc : Continuous (fun z : ℂ => z+(s:ℂ)*Complex.I) := continuous_id.add continuous_const
  have h := hc.closure_preimage_subset X hz
  change z + ((-s:ℝ):ℂ)*Complex.I ∈
    closure ((Homeomorph.addRight (((s+s:ℝ):ℂ)*Complex.I)) ⁻¹' X)
  rw [← Homeomorph.preimage_closure]
  change z + ((-s:ℝ):ℂ)*Complex.I + ((s+s:ℝ):ℂ)*Complex.I ∈ closure X
  push_cast
  rw [add_assoc,← add_mul,neg_add_cancel_left]
  exact h

theorem down_pair (hΩ : ‖Ω‖ = 1) (hr : PlanarRigid Ω M)
    (hx : IsOpen X) (hb : Bornology.IsBounded X) (hy : IsOpen Y) (hc : Bornology.IsBounded Y) (s : ℝ) :
    mutualInfo Ω (M (down s X)) (M (down s Y)) = mutualInfo Ω (M X) (M Y) := by
  obtain ⟨u,hu,hm⟩ := hr 1 (-((s:ℂ)*Complex.I))
  have ht (Z : Set ℂ) (ho : IsOpen Z) (hk : Bornology.IsBounded Z) :
      M (down s Z) = UniqueCFT.Geometry.Wedge.conjugate u (M Z) := by
    simpa only [down,rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using hm Z ho hk
  rw [ht X hx hb,ht Y hy hc]
  simpa only [hu] using mutualInfo_conjugate u hΩ (M X) (M Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
