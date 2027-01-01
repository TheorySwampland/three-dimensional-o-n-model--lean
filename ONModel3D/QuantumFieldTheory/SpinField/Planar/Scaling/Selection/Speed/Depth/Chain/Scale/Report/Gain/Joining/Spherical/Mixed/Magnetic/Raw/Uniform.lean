module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Program

/-! The raw magnetic scalar admits the same uniform estimate in every chart. The original frame is the special case with no enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Mixed.Terminal Pocket
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ}
    {o : F.Tables} {U C' a : ℝ}
local notation "χ" => AddMonoidHom.id ℝ

theorem uniform_strong (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends)
    (hu : F.protect ≤ U) (hF : Fit {F with protect := U})
    (hc : base t η ≤ C') (ha : mark t η ≤ a) :
    ∃ M > (0:ℝ), ∀ p : Grade.Raw t b η C A Δ, ∀ w : Atlas.Space, ‖w‖ = 1 →
      Cost b p.L p.D {F with protect := U} χ w (width F b) C' (bound F Δ) M
        a (height C η) (slope F η) := by
  let K := width F b
  obtain ⟨M,hM⟩ := desk b (0 : Module.End ℝ (κ → ℝ)) χ (bound F Δ*C')
  have ht : Width F b.unit K := (div_le_iff₀ b.unit.property).mp (le_max_right _ _)
  refine ⟨max M A,hM.pos.trans_le (le_max_left _ _),?_⟩
  intro p w hw
  have hq : 0 ≤ C := (zero_le_one.trans (le_max_left _ _)).trans p.paid
  have hv := estimate_strong p hf hu hc ha
  have hr : Rate χ C' a := ⟨fun x y => norm_mul_le x y, norm_one.le,
    (rate t η).large.trans hc,(mark_pos t η).trans_le ha⟩
  refine ⟨hF,he,hr,hw,ht,le_max_left _ _,bound_one F Δ,?_,
    mul_nonneg hq (Real.exp_pos _).le,mul_nonneg η.nonneg (gapRate_pos _).le,
    fun z _ => ⟨_,induced_changes p.K p.δ _ z w,charge_le p le_rfl (by norm_num)⟩,
    fun z _ => ⟨_,induced_changes p.K p.δ _ z w,charge_le p (by norm_num) le_rfl⟩,
    hv,fun z hz => (agree p.exchangeable p.continuous p.conformal hz hw).estimate b p.D hF hv⟩
  have hm : M ≤ max M A := le_max_left _ _
  refine ⟨hM.large.trans hm,hM.rows.trans hm,?_,fun i => (hM.left i).trans hm,
    fun i => (hM.right i).trans hm,fun i j => (hM.front i j).trans hm,
    fun i j => (hM.rear i j).trans hm⟩
  intro i j
  change ‖Book.entry p.D i j‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (p.bound i j).trans (le_max_right _ _)

theorem uniform (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends) :
    ∃ M > (0:ℝ), ∀ p : Grade.Raw t b η C A Δ, ∀ w : Atlas.Space, ‖w‖ = 1 →
      Cost b p.L p.D F χ w (width F b) (base t η) (bound F Δ) M (mark t η) (height C η) (slope F η) :=
  uniform_strong t b η C A Δ hf he le_rfl hf le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
