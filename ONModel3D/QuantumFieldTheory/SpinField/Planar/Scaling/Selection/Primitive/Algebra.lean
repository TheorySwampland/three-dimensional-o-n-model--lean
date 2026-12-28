module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Algebra.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Reading

/-! Center each response reading by a constant. This changes no
derivative and therefore does not change any marker velocity identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing

open PowerSeries Selection.Terminal Selection.Linear Selection.Branch Selection.Valuation

variable {ι α : Type} (T : Observation ι α)

def centered : Observation ι (ι ⊕ α) where
  seed := Sum.elim (fun _ => 0) T.seed
  shift z j := Sum.inr (T.shift (Sum.elim T.row id z) j)
  row := Sum.inl

variable {T}

theorem centered_growth (h : Growth T) : Growth (centered T) := by
  have he (w : List ι) (z : α) : w.foldl (centered T).shift (Sum.inr z) =
      Sum.inr (w.foldl T.shift z) := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih => exact ih (T.shift z i)
  rintro (i|z)
  · obtain ⟨B,hB,hb⟩ := h (T.row i)
    refine ⟨B,hB,fun w => ?_⟩
    cases w with
    | nil =>
      change ‖(0:ℂ)‖ ≤ B^(0+1) * (Nat.factorial 0:ℝ)
      simpa using hB.le
    | cons j w =>
      change ‖(centered T).seed (w.foldl (centered T).shift (Sum.inr (T.shift (T.row i) j)))‖ ≤ _
      rw [he]
      exact hb (j::w)
  obtain ⟨B,hB,hz⟩ := h z
  exact ⟨B,hB,fun w => by rw [he]; exact hz w⟩

variable [Fintype ι] {F : ι → MvPowerSeries ι ℂ}

theorem centered_lift (T : Observation ι α) (a : Arc ι) :
    (centered T).lift a =
      Sum.elim (fun i => T.lift a (T.row i) - C (T.seed (T.row i))) (T.lift a) := by
  apply ((centered T).controlled a).unique
  constructor
  · rintro (i|z)
    · change constantCoeff (T.lift a (T.row i)-C (T.seed (T.row i))) = 0
      rw [map_sub,(T.controlled a).1,constantCoeff_C,sub_self]
    exact (T.controlled a).1 z
  rintro (i|z)
  · change derivative (T.lift a (T.row i)-C (T.seed (T.row i))) = _
    rw [map_sub,derivative_C,sub_zero]
    exact (T.controlled a).2 _
  exact (T.controlled a).2 z

theorem centered_marker (h : MarkerAlong F T.response) :
    MarkerAlong F (centered T).response := by
  intro a ha n hf
  have he : rate n ((centered T).response a) = rate n (T.response a) := by
    funext i
    rw [rate,Observation.response,centered_lift]
    change reduction n (derivative (T.lift a (T.row i)-C (T.seed (T.row i)))) = _
    rw [map_sub,derivative_C,sub_zero]
    rfl
  rw [he]
  exact h a ha n hf

theorem centered_jets (h : JetReading F T) : JetReading F (centered T) := by
  rintro (i|z)
  · obtain ⟨p,hp⟩ := h (T.row i)
    refine ⟨p-MvPowerSeries.C (T.seed (T.row i)),fun b hb n hn => ?_⟩
    rw [centered_lift]
    change coeff n (T.lift b (T.row i)-C (T.seed (T.row i))) = _
    rw [map_sub,map_sub b,map_sub,hp b hb n hn]
    rw [show b (MvPowerSeries.C (T.seed (T.row i))) = C _ from b.commutes _]
  obtain ⟨p,hp⟩ := h z
  exact ⟨p,fun b hb n hn => by rw [centered_lift]; exact hp b hb n hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing
end

/-! Remove closure assumptions from the observation system. The
original collection need not already contain the input coordinates,
their analytic functions, or any products. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing

open Selection.Terminal Selection.Projection Selection.Branch Selection.Linear

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {F : ι → Formal ι}

theorem marker (hm : MarkerAlong F T.response) :
    MarkerAlong F (free (coordinate T)).response := by
  intro a ha n hf
  have he : (free (coordinate T)).response a = T.response a := by
    funext i
    rw [free_response,Observation.response,coordinate_lift T a ha]
    rfl
  rw [he]
  exact hm a ha n hf

theorem probe (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hz : ∀ i, T.seed (T.row i) = 0) (hj : JetReading F T) : AnalyticProbe F := by
  apply Inverse.probe (algebra (coordinate T)) (free_growth (coordinate_closed hg))
    (free_includes _ (coordinate_includes T)) (marker hm) hf _ (free_jets _ (coordinate_jets hj))
  intro i
  exact (MvPolynomial.aeval_X _ _).trans (hz i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.ObservationRing
