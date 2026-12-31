module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Project

/-! A weighted long period and an ordinary short period driven by the original analytic change of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint
open Chart (Majorant)

variable {κ κ' : Type} {F : Frame κ} {H : Frame κ'} {o : F.Tables} {p : H.Tables}
    (t : Gain H p)

variable {t} {ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {N : Tuning κ} {M : Tuning κ'} {r : ℕ} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) {q : H.Solvable ι' M r p W}
    (d : Reading t q.response)
    (b : Wide) (C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ)

def driven (u v : ℝ) (x : Space F H) : (Fin r → ℝ) →L[ℝ] Space F H :=
  pair.comp ((s.flow u v (left x)).prod
    ((d.flow u v (right x)).comp (C (t.project F (widen F H u b.val x)))))

theorem driven_apply (u v : ℝ) (x : Space F H) (g : Fin r → ℝ) :
    driven s d b C u v x g = pair (s.flow u v (left x) g,
      d.flow u v (right x) (C (t.project F (widen F H u b.val x)) g)) := rfl

def device (y : Domain F H) :
    Readout F.Tone H.Tone (Fin r → ℝ) (Output r) (Output r) →L[ℝ] (Fin r → ℝ) →L[ℝ] Space F H :=
  couple (s.response.map y.1) (d.symbol.map y.2.1) (C (t.project F y.2.2))

set_option maxHeartbeats 800000 in
theorem device_analytic (hc : AnalyticAt ℝ C (Joint.base F H o p b.val)) :
    AnalyticAt ℝ (device s d C) (o,t.sheet,Joint.base F H o t.sheet b.val) := by
  let a := ContinuousLinearMap.fst ℝ F.Tables (H.Tables × Space F H)
  let b₁ := ContinuousLinearMap.snd ℝ F.Tables (H.Tables × Space F H)
  let j := ContinuousLinearMap.fst ℝ H.Tables (Space F H)
  let e := ContinuousLinearMap.snd ℝ H.Tables (Space F H)
  exact analytic_couple
    (s.response.analytic.comp_of_eq (a.analyticAt _) rfl)
    (d.symbol.analytic.comp_of_eq ((j.comp b₁).analyticAt _) rfl)
    (hc.comp_of_eq (((t.project F).comp (e.comp b₁)).analyticAt _) (t.project_base o _))

theorem device_apply (u : Wide) (hu : u.val ≤ b.val) {v : ℝ} (hv : u.val < v) (x : Space F H) :
    device s d C ((o,t.sheet,Joint.base F H o t.sheet b.val) +
      input F H u b (x - Joint.base F H o t.sheet u.val))
      (Readout.both (F.emit r u hv) (H.emit r u hv)) = driven s d b C u.val v x := by
  rw [Joint.replace F H o t.sheet s.steady (t.steady q.steady) u b hu]
  apply ContinuousLinearMap.ext
  intro g
  rw [device,couple_apply,driven_apply,s.flow_eq u hv,d.flow_eq u hv]

set_option maxHeartbeats 800000 in
theorem driven_bound (hc : AnalyticAt ℝ C (Joint.base F H o p b.val)) :
    ∃ ρ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (u : Wide) (v : ℝ), u.val ≤ b.val → u.val < v →
      Majorant (driven s d b C u.val v) (Joint.base F H o t.sheet u.val) ρ (K/(v-u.val)) ∧
        ‖driven s d b C u.val v (Joint.base F H o t.sheet u.val)‖ ≤ K/(v-u.val) := by
  obtain ⟨ρ,hρ,K,hK,h⟩ := uniform (W := Space F H) (device_analytic s d b C hc) (Nat.cast_nonneg r)
  refine ⟨ρ,hρ,K,hK,fun u v hu hv => ?_⟩
  obtain ⟨hb,hn⟩ := h (Joint.base F H o t.sheet u.val) (input F H u b) (input_norm F H u b)
    (v-u.val) (sub_pos.mpr hv) (Readout.both (F.emit r u hv) (H.emit r u hv))
    (by rw [Readout.both_norm]; exact max_le (F.emit_norm u hv) (H.emit_norm u hv))
  constructor
  · simpa only [device_apply s d b C u hu hv] using hb
  rw [← device_apply s d b C u hu hv,sub_self,map_zero,add_zero]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
