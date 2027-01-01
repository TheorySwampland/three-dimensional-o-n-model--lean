module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Endomorphism

/-! Move every mode strictly below the desired root threshold
into the decaying operator, uniformly over all its input vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_zero kill_sub kill_smul kill_map)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem recut {l : List ℝ} {H A : ℕ → E →L[ℝ] E} {r t C : ℝ}
    (ht : 0 < t) (hr : t < r) (hC : 0 ≤ C) (hh : ∀ j, ‖H j‖ ≤ C*t^j)
    (hl : ∀ c ∈ l, 0 ≤ c) (ha : ∀ I : E, kill l (fun j => A j I - H j I) = 0) :
    ∃ (R : ℕ → E →L[ℝ] E) (q : ℝ), q ∈ Set.Ioo (0:ℝ) r ∧
      ∃ K ≥ (0:ℝ), (∀ j, ‖R j‖ ≤ K*q^j) ∧
      ∃ s : List ℝ, (∀ c ∈ s, r ≤ c) ∧ kill s (A-R) = 0 := by
  have hk : kill l (A-H) = 0 := kill_operators ha
  obtain ⟨s,f,v,hs,hf,hu,hv⟩ := separate_roots r hl hk
  obtain ⟨q,hq,D,hD,hd⟩ := fast_bound (ht.trans hr) hf hv
  refine ⟨H+v,max t q,⟨ht.trans_le (le_max_left _ _),max_lt hr hq.2⟩,
    C+D,add_nonneg hC hD,?_,s,hs,?_⟩
  · intro j
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hh j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le
        (le_max_left _ _) j) hC))
      ((hd j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.le
        (le_max_right _ _) j) hD)))
  · rwa [← sub_sub]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
