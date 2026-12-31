module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Detector

/-! Read the detector and the short-period increment on the first
component of the common network. The letter period is a positive
integral power of the short period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Table (Map)
open Letter.Period.Magnetic (detector_analytic)

variable {κ κ' ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} (H : Frame κ') {N : Tuning κ}
    {r : ℕ} {o : F.Tables} (p : H.Tables) {V : Family → ℝ}
    (s : F.Solvable ι N r o V) {u v : Wide}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Map F.Tone → E}

def probe (u v : Wide) (D : Map F.Tone → E) (x : Space F H) : (Fin r → ℝ) →L[ℝ] E :=
  (fderiv ℝ D (F.widen u.val v.val (left x))).comp (s.flow u.val v.val (left x))

def increment (u v : Wide) (d : ℕ) (x : Space F H) : (Fin r → ℝ) →L[ℝ] Fin r → ℝ :=
  (1 + (s.equationAt v).period (F.widen u.val v.val (left x))) ^ d - 1

theorem probe_base (huv : u.val ≤ v.val) :
    probe H s u v D (base F H o p u.val) =
      (fderiv ℝ D (F.slice o v.width)).comp (s.flow u.val v.val (F.slice o u.width)) := by
  have he : F.widen u.val v.val (F.slice o u.val) = F.slice o v.width :=
    F.slice_widen s.steady u v huv
  rw [probe,base,left_pair,he]
  rfl

theorem probe_analytic [CompleteSpace E] (huv : u.val < v.val)
    (hd : AnalyticAt ℝ D (F.slice o v.width)) :
    AnalyticAt ℝ (probe H s u v D) (base F H o p u.val) := by
  obtain ⟨_,_,R,_,hR,_⟩ := s.exists_response
  have h := detector_analytic R u.nonneg huv v.le_one hd
  unfold Letter.Period.Magnetic.detector at h
  rw [hR] at h
  exact h.comp_of_eq (left.analyticAt _) (left_pair _)

omit [Nonempty κ] in
theorem increment_analytic (d : ℕ) (huv : u.val ≤ v.val) :
    AnalyticAt ℝ (increment H s u v d) (base F H o p u.val) := by
  have h := (s.equationAt v).period_analytic.comp_of_eq
    (((F.widen u.val v.val).comp left).analyticAt (base F H o p u.val))
    (by rw [ContinuousLinearMap.comp_apply,base,left_pair]; exact F.slice_widen s.steady u v huv)
  exact ((analyticAt_const.add h).pow d).sub analyticAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
