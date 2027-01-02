module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar.Tolerance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Estimate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Every registered diagram may use its own centers for the terminal
reading. The same width keeps the exponent in the integrable range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Network.Volume (unitVolume unitVolume_eq unitVolume_pos)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure
open Spherical.Pressure.Convolution.Raw (Priced)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : ℝ}

theorem polar_priced (l : Grade.Gain F o) (b : Book κ)
    (hf : Fit F) (he : F.ends = b.ends) (hη : 0 < η) (hu : η ≤ 1)
    (ξ : Wide) (hξ : ξ.val ≤ polarTolerance F b η) (C A Δ : ℝ) :
    ∃ M : Model F, 1 ≤ M.radius ∧ Hard.shift M ≤ 1/4 ∧ ∃ D > (0:ℝ),
      ∀ (p : Grade.Raw l b ξ C A Δ) {I : Type} (u : I → Atlas.Space) (S : Finset I),
        Priced p M u (1/8) S D := by
  obtain ⟨M,_,hR,_,_,hl,T,_,hp⟩ := polar_terminal l b hf he hη ξ hξ C A Δ
  refine ⟨M,by linarith only [hR],?_,max 1 T,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  · have hv : unitVolume ≤ 5 := by rw [unitVolume_eq]; linarith only [Real.pi_lt_d2]
    have ht := mul_le_mul_of_nonneg_left (gapRate_le_one F.ratio.val) M.loss_pos.le
    have hw := mul_le_mul_of_nonneg_left hv
      (mul_nonneg (mul_nonneg M.loss_pos.le (gapRate_pos F.ratio.val).le)
        (by norm_num : (0:ℝ) ≤ 8))
    unfold Hard.shift
    linarith only [hl,hu,ht,hw]
  intro p I u S
  refine ⟨zero_le_one.trans (le_max_left _ _),fun g hg => ?_⟩
  refine (hp p g ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,fun i => ⟨i,Finset.mem_univ i,?_⟩⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (M.price_pos _ _).le)
  rw [dist_self,zero_add]
  exact Mixed.Pocket.radius_bound hg i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
