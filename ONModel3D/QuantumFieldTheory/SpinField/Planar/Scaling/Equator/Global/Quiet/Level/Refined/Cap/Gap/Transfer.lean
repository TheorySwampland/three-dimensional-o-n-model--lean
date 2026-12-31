module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Initial

/-! The initial vector belongs to the magnetic subspace whenever
the exterior preparation is magnetic. Only its membership in the
closed span of reflected families enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Metric Filter UniqueCFT.Modular Quarter
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped Real InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {T : Set ℂ} {A : VonNeumannAlgebra H}
    {U : Motion H} {p : ℂ} {q R s : ℝ} {X : Set (ℝ → H)} {Y : H →L[ℂ] H}

structure Transfer (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (p : ℂ) (R q : ℝ)
    (X : Set (ℝ → H)) : Prop extends Family X q where
  base : Cyclic (M (ball p R)) Ω
  dual : Cyclic (M (ball p R)).commutant Ω
  smaller : ∀ s ∈ Ioc (0:ℝ) 1, ∃ (g : Cyclic (M (ball p (s*R))) Ω)
    (g' : Cyclic (M (ball p (s*R))).commutant Ω),
    ∀ B ∈ M (ball p (s*R)), ∀ x ∈ X,
      ⟪test base dual B (π/2),x 1⟫_ℂ = ⟪test g g' B (π/2),x s⟫_ℂ

theorem Transfer.even (d : Transfer M Ω p R q X)
    (hΩ : ‖Ω‖ = 1) (hv : U Ω = Ω) (hm : conjugate U (M (ball p R)) = M (ball p R))
    (hs : s ∈ Ioc (0:ℝ) 1) (hi : M (ball p (s*R)) ≤ M (ball p R))
    (hy : Y ∈ (M (ball p R)).commutant) (hx : ‖Y Ω‖ = 1)
    (ha : average d.base d.dual U Y ∈ initial X) :
    Quarter.Even (M (ball p (s*R))) Ω (Y Ω) (U (Y Ω)) ((‖Y‖+1)*s^q) := by
  obtain ⟨g,g',hg⟩ := d.smaller s hs
  obtain ⟨hb,he⟩ := averaged d.base d.dual hy hx hΩ U hv hm
  intro B hB hn
  have hh : ‖test g g' B (π/2)‖ ≤ 1 := by
    have hl := test_norm g g' hB
    have hu : ‖star B Ω‖ ≤ 1 :=
      ((star B).le_of_opNorm_le ((norm_star _).trans_le hn) Ω).trans_eq (by rw [hΩ,one_mul])
    have hw : ‖B Ω‖ ≤ 1 := (B.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,one_mul])
    have hy' := hl.trans (mul_le_mul hu hw (norm_nonneg _) zero_le_one)
    exact le_of_sq_le_sq (by simpa using hy') zero_le_one
  rw [he _ (hi hB)]
  exact (d.toFamily.test hs (hg _ hB) hh ha).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hs.1.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
