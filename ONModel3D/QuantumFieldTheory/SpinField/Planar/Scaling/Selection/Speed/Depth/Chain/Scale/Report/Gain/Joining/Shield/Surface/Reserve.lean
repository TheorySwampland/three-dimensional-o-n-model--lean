module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Margin

/-! Choose the hollow, cutting and transfer scales once at the maximum required protection. Use the same physical tuning for the smaller template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Filter
variable {κ : Type}

theorem prepare_strong (F : Frame κ) {U : ℝ} (hL : 4096 ≤ F.protect)
    (hU : F.protect ≤ U) :
    ∃ N : Tuning κ, N.finer ≠ 0 ∧ F.Soft N ∧ Margins {F with protect := U} N ∧
      ∀ᶠ K : ℝ in atTop, Spacious F N K := by
  let G := {F with protect := U}
  obtain ⟨N,hN,hs,hh⟩ := prepareWide G
  obtain ⟨K,hK⟩ := hh.exists
  have hm := hK.ample.margins
  have hl := (by norm_num : (0:ℝ) ≤ 4096).trans hL
  refine ⟨N,hN,?_,hm,?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hU 2)
      (F.finer N.soft).property.le).trans_lt hs
  filter_upwards [(hm.weaken (F := F) hl hU).ample] with B hB
  exact ⟨hB,hK.span⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
