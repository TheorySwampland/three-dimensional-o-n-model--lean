module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Geometric

/-! Test operator-valued recurrences on arbitrary inputs. A single
spectral split can then be performed in the operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_zero kill_sub kill_smul kill_map)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem kill_eval (l : List ℝ) (A : ℕ → E →L[ℝ] E) (I : E) (j : ℕ) :
    kill l (fun k => A k I) j = (kill l A j) I :=
  congrFun (kill_map l (ContinuousLinearMap.apply ℝ E I).toLinearMap A) j

theorem kill_operators {l : List ℝ} {A : ℕ → E →L[ℝ] E}
    (h : ∀ I : E, kill l (fun k => A k I) = 0) : kill l A = 0 := by
  funext j
  refine ContinuousLinearMap.ext fun I => ?_
  change (kill l A j) I = 0
  rw [← kill_eval,h]
  rfl

theorem kill_replace {l : List ℝ} {A R : ℕ → E →L[ℝ] E}
    (hk : kill l (A-R) = 0) (I : E) (L : E →L[ℝ] ℝ) (y : ℕ → E)
    (he : ∀ k, L (y k) = L (A k I)) :
    kill l (fun k => L (y k - R k I)) = 0 := by
  have ht := kill_map l L.toLinearMap (fun k => (A-R) k I)
  have hu : kill l (fun k => (A-R) k I) = 0 := by
    funext j
    rw [kill_eval,hk]
    rfl
  rw [hu] at ht
  simp only [Pi.sub_apply,_root_.sub_apply,ContinuousLinearMap.coe_coe,map_sub,
    Pi.zero_apply,map_zero] at ht
  simp only [map_sub,he]
  exact ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
