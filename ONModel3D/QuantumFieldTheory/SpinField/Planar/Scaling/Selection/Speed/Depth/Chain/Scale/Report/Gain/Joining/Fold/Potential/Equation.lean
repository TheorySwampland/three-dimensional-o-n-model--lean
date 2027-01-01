module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Transport

/-! The dual source is recovered exactly on every finite test after interpolation. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Solve canonical assemble basis assemble_map factor assemble_forward symmetric_sum symmetric_scale layers)
open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m n k : ℕ} {q : ℕ → Letters A}
    {K : Channel (width m) A} {κ d D e B : ℝ} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ} {β : Group3 →* Equiv.Perm A}
    {u : ∀ n, Sampling X (n+1)} {w₀ w : Solve q s X} {ξ : X}
    {Y V : X → Actual.Jet.Field q} {F T : X → Actual.Jet.Law A s}
    (hy : Actual.Jet.Built hc hκ hq u w₀ Y F)

namespace Built

theorem measured (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ)
    {N : ℕ} (L : Detector A X) (hN : L.sites ⊆ box N) (hs : N ≤ s)
    (hv : ∀ i, Reverse.center L hN hs ((atSample hc hκ hq u w Y F V T n i).2 j) = 0)
    (x : X) : Reverse.center L hN hs (T x (n+1) j) = 0 := by
  rw [(h.next n x j).2,assemble_map]
  simp only [Function.comp_def,hv,assemble,smul_zero,sum_const_zero]

variable [FiniteDimensional ℝ X]
include hy

theorem step (h : Built hc hκ hq u w ξ Y F V T) (n j : ℕ)
    (hv : ∀ i f, (atSample hc hκ hq u w Y F V T n i).2 j f =
      Reverse.feedback hc hκ hq s (atSample hc hκ hq u w Y F V T n i).1 j f +
      (source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j).2 f +
      (atSample hc hκ hq u w Y F V T n i).2 (j+1) (Reverse.predict hc hκ hq s j f))
    (x : X) : Interior.defect hc hκ hq (T x (n+1)) (layers hκ hq (V x) (n+1)) j =
      (source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) j).2 := by
  apply LinearMap.ext
  intro f
  rw [Interior.defect,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply]
  change _ - Actual.Jet.Built.action hc hκ hq j f (V x (n+1) j) = _
  have he : assemble (u n) (fun i =>
      source hc hκ hq (Y ((u n).point i)) (F ((u n).point i))
        (V ((u n).point i)) (T ((u n).point i)) (n+1) j) x =
      source hc hκ hq (Y x) (F x) (V x) (T x) (n+1) j := h.grade hy (n+1) j (u n) x
  rw [(h.next n x j).2,(h.next n x (j+1)).2,(h.next n x j).1,← he]
  simp only [assemble,map_sum,map_smul,Prod.snd_sum,Prod.smul_snd,LinearMap.sum_apply,
    LinearMap.smul_apply,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hv,smul_add,smul_add]

  rw [add_sub_cancel_right]
  exact add_sub_cancel_left _ _

end Built

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
