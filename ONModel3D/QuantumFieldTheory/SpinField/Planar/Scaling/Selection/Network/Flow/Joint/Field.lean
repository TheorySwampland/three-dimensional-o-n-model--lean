module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Loss

/-! The short and long periods respond to a common insertion, with
the matrix of the second response read on the joint table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Table (Map)
open Chart (Majorant)

variable {κ κ' ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {F : Frame κ} {H : Frame κ'} {N : Tuning κ} {M : Tuning κ'}
    {r : ℕ} {o : F.Tables} {p : H.Tables} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) (t : H.Solvable ι' M r p W)
    (b : Wide) (C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ)

def field (u v : ℝ) (x : Space F H) : (Fin r → ℝ) →L[ℝ] Space F H :=
  pair.comp ((s.flow u v (left x)).prod
    ((t.flow u v (right x)).comp (C (widen F H u b.val x))))

theorem field_apply (u v : ℝ) (x : Space F H) (g : Fin r → ℝ) :
    field s t b C u v x g =
      pair (s.flow u v (left x) g,t.flow u v (right x) (C (widen F H u b.val x) g)) := rfl

abbrev Output (r : ℕ) := Map (Wide × (Family × Fin r))

def transform (y : Domain F H) :
    Readout F.Tone H.Tone (Fin r → ℝ) (Output r) (Output r) →L[ℝ] (Fin r → ℝ) →L[ℝ] Space F H :=
  couple (s.response.map y.1) (t.response.map y.2.1) (C y.2.2)

set_option maxHeartbeats 800000 in
theorem transform_analytic (hc : AnalyticAt ℝ C (base F H o p b.val)) :
    AnalyticAt ℝ (transform s t C) (o,p,base F H o p b.val) := by
  let a := ContinuousLinearMap.fst ℝ F.Tables (H.Tables × Space F H)
  let b₁ := ContinuousLinearMap.snd ℝ F.Tables (H.Tables × Space F H)
  let d := ContinuousLinearMap.fst ℝ H.Tables (Space F H)
  let e := ContinuousLinearMap.snd ℝ H.Tables (Space F H)
  exact analytic_couple
    (s.response.analytic.comp_of_eq (a.analyticAt _) rfl)
    (t.response.analytic.comp_of_eq ((d.comp b₁).analyticAt _) rfl)
    (hc.comp_of_eq ((e.comp b₁).analyticAt _) rfl)

theorem transform_apply (u : Wide) (hu : u.val ≤ b.val) {v : ℝ} (hv : u.val < v) (x : Space F H) :
    transform s t C ((o,p,base F H o p b.val) + input F H u b (x - base F H o p u.val))
      (Readout.both (F.emit r u hv) (H.emit r u hv)) = field s t b C u.val v x := by
  rw [replace F H o p s.steady t.steady u b hu]
  apply ContinuousLinearMap.ext
  intro g
  rw [transform,couple_apply,field_apply,s.flow_eq u hv,t.flow_eq u hv]

set_option maxHeartbeats 800000 in
theorem bound (hc : AnalyticAt ℝ C (base F H o p b.val)) :
    ∃ ρ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (u : Wide) (v : ℝ), u.val ≤ b.val → u.val < v →
      Majorant (field s t b C u.val v) (base F H o p u.val) ρ (K/(v-u.val)) ∧
        ‖field s t b C u.val v (base F H o p u.val)‖ ≤ K/(v-u.val) := by
  obtain ⟨ρ,hρ,K,hK,h⟩ := uniform (W := Space F H) (transform_analytic s t b C hc)
    (Nat.cast_nonneg r)
  refine ⟨ρ,hρ,K,hK,fun u v hu hv => ?_⟩
  obtain ⟨hb,hn⟩ := h (base F H o p u.val) (input F H u b) (input_norm F H u b)
    (v-u.val) (sub_pos.mpr hv) (Readout.both (F.emit r u hv) (H.emit r u hv))
    (by rw [Readout.both_norm]; exact max_le (F.emit_norm u hv) (H.emit_norm u hv))
  constructor
  · simpa only [transform_apply s t b C u hu hv] using hb
  rw [← transform_apply s t b C u hu hv,sub_self,map_zero,add_zero]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
