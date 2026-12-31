module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Transfer

/-! Normalize the smaller disk independently. Replacing its quarter
test by an isometric image preserves the reflected estimate, while
the base disk keeps its original physical frame. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Metric UniqueCFT.Modular Quarter
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {U : Motion H} {p : ℂ} {q R s : ℝ} {X : Set (ℝ → H)} {Y : H →L[ℂ] H}

structure Frame (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (p : ℂ) (R q : ℝ)
    (X : Set (ℝ → H)) : Prop extends Family X q where
  base : Cyclic (M (ball p R)) Ω
  dual : Cyclic (M (ball p R)).commutant Ω
  smaller : ∀ s ∈ Ioc (0:ℝ) 1, ∀ B ∈ M (ball p (s*R)), ‖B‖ ≤ 1 →
    ∃ v : H, ‖v‖ ≤ 1 ∧ ∀ x ∈ X, ⟪test base dual B (π/2),x 1⟫_ℂ = ⟪v,x s⟫_ℂ

theorem test_le {D : VonNeumannAlgebra H} (g : Cyclic D Ω) (g' : Cyclic D.commutant Ω)
    (hΩ : ‖Ω‖ = 1) (hB : Y ∈ D) (hn : ‖Y‖ ≤ 1) : ‖test g g' Y (π/2)‖ ≤ 1 := by
  have hl := test_norm g g' hB
  have hu : ‖star Y Ω‖ ≤ 1 :=
    ((star Y).le_of_opNorm_le ((norm_star _).trans_le hn) Ω).trans_eq (by rw [hΩ,one_mul])
  have hw : ‖Y Ω‖ ≤ 1 := (Y.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,one_mul])
  exact le_of_sq_le_sq (by simpa using hl.trans (mul_le_mul hu hw (norm_nonneg _) zero_le_one)) zero_le_one

theorem Transfer.frame (d : Transfer M Ω p R q X) (hΩ : ‖Ω‖ = 1) : Frame M Ω p R q X := by
  refine ⟨d.toFamily,d.base,d.dual,fun s hs B hB hn => ?_⟩
  obtain ⟨g,g',hg⟩ := d.smaller s hs
  exact ⟨_,test_le g g' hΩ hB hn,hg _ hB⟩

theorem Frame.even (d : Frame M Ω p R q X)
    (hΩ : ‖Ω‖ = 1) (hv : U Ω = Ω) (hm : conjugate U (M (ball p R)) = M (ball p R))
    (hs : s ∈ Ioc (0:ℝ) 1) (hi : M (ball p (s*R)) ≤ M (ball p R))
    (hy : Y ∈ (M (ball p R)).commutant) (hx : ‖Y Ω‖ = 1)
    (ha : average d.base d.dual U Y ∈ initial X) :
    Quarter.Even (M (ball p (s*R))) Ω (Y Ω) (U (Y Ω)) ((‖Y‖+1)*s^q) := by
  obtain ⟨hb,he⟩ := averaged d.base d.dual hy hx hΩ U hv hm
  intro B hB hn
  obtain ⟨v,hv',hg⟩ := d.smaller s hs B hB hn
  rw [he _ (hi hB)]
  exact (d.toFamily.test hs hg hv' ha).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hs.1.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
