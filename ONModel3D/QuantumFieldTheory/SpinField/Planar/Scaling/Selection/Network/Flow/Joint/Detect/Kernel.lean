module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Response

/-! A kernel test at a small width transfers to every larger
width, since the weights of the individual entries never vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

variable {κ κ' ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {F : Frame κ} {H : Frame κ'} {N : Tuning κ} {M : Tuning κ'}
    {r : ℕ} {o : F.Tables} {p : H.Tables} {V W : Family → ℝ}
    (s : F.Solvable ι N r o V) (t : H.Solvable ι' M r p W)
    {a b u v γ : ℝ}

theorem kernel (ha : 0 ≤ a) (hab : a < b) (hau : a ≤ u) (huv : u < v) (hbv : b ≤ v)
    (hv : v ≤ 1) (g : Fin r → ℝ) :
    s.flow a b (F.slice o a) g = 0 ↔ s.flow u v (F.slice o u) g = 0 := by
  obtain ⟨_,_,R,_,he,_⟩ := s.exists_response
  have h := R.restrict a u b v ha hau huv hab hbv hv _
    (Metric.mem_ball_self R.radius)
  rw [he,R.reference _ _ ha hau (huv.le.trans hv)] at h
  have h₁ := DFunLike.congr_fun h g
  rw [ContinuousLinearMap.comp_apply] at h₁
  rw [← h₁]
  refine ⟨fun hx => by rw [hx,map_zero],fun hx => Table.ext fun i => ?_⟩
  have hi := congrArg (Table.eval i) hx
  change Table.relax F.size F.size_nonneg F.measurable_tone b v (s.flow a b (F.slice o a) g) i = 0 at hi
  rw [Table.relax_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Real.exp_pos _).ne'

variable {w : Wide} {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Table.Map F.Tone →L[ℝ] Y} {J : (Fin r → ℝ) ≃L[ℝ] Y}

theorem injective (ha : 0 ≤ a) (hab : a < b) (hbw : b ≤ w.val)
    (hbu : b ≤ u) (hug : u < γ) (hg : γ ≤ 1) (hbv : b < v) (hv : v ≤ 1)
    (hJ : D.comp (s.flow b v (F.slice o b)) = J.toContinuousLinearMap)
    (hc : C (base F H o p w.val) = 1)
    (h : ∀ g, right (field s t w C a b (base F H o p a) g) = 0 →
      left (field s t w C a b (base F H o p a) g) = 0) :
    Function.Injective (t.flow u γ (H.slice p u)) := by
  rw [injective_iff_map_eq_zero]
  intro g hzero
  have h₀ := (kernel t ha hab (hab.le.trans hbu) hug (hbu.trans hug.le) hg g).mpr hzero
  have he := h g
  rw [field_apply,reference F H o p s.steady t.steady ha (hab.le.trans hbw) w.le_one,
    hc,show (1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ) g = g from rfl,right_pair,left_pair] at he
  simp only [base,left_pair,right_pair] at he
  have h₁ := (kernel s ha hab hab.le hbv hbv.le hv g).mp (he h₀)
  apply J.injective
  change J.toContinuousLinearMap g = J.toContinuousLinearMap 0
  rw [← hJ,ContinuousLinearMap.comp_apply,h₁,map_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
