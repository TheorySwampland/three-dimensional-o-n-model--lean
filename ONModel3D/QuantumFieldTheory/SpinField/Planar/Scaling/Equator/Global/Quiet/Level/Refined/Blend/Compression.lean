module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common compression on the original Hilbert space. Its
defects at the two vectors are positive and differ by the
compressed difference of the two effects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {f : A →ₚ[ℂ] ℂ}
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

structure Compression (Ω : H) (Y : H →L[ℂ] H) (ε t : ℝ) (W : H →L[ℂ] H) : Prop where
  bound : ‖W‖ ≤ 1
  real : ∀ z, (((expect z W).re:ℝ):ℂ) = expect z W
  first : ∀ z, ‖W z‖^2 ≤ (expect z W).re
  second : ∀ z, (1-t)*‖W z‖^2 + t*‖Y (W z)‖^2 ≤ (expect z W).re
  loss : 1 - (expect Ω W).re ≤ t*ε

theorem Majorant.compress (h : Majorant π Ω (Y Ω) ε t f) (hΩ : ‖Ω‖ = 1)
    (hc : ∀ a, π a * Y = Y * π a) :
    ∃ W, (∀ a, π a * W = W * π a) ∧ Compression Ω Y ε t W := by
  obtain ⟨T,hn,hT,he⟩ := contract π f Ω h.first
  let W := T ∘L adjoint T
  have hu (z : H) : expect z W = ((‖adjoint T z‖^2:ℝ):ℂ) := by
    rw [expect_apply,show W z = T (adjoint T z) from rfl,← adjoint_inner_left,
      inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have hv (z : H) : (expect z W).re = ‖adjoint T z‖^2 := by rw [hu,Complex.ofReal_re]
  refine ⟨W,intertwines he,?_,?_,?_,?_,?_⟩
  · refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg T)).trans (by rwa [one_mul])
  · intro z
    rw [hv,hu]
  · intro z
    rw [hv]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((T.le_of_opNorm_le hn _).trans_eq (one_mul _)) 2
  · intro z
    rw [hv]
    exact h.control (Y := Y) hT he hc _
  rw [hv]
  have hh : (⟪start f,adjoint T Ω⟫_ℂ).re = 1 := by
    rw [adjoint_inner_right,hT,show (⟪Ω,Ω⟫_ℂ).re = ‖Ω‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) Ω,hΩ,one_pow]
  have hd := sq_nonneg ‖start f-adjoint T Ω‖
  rw [norm_sub_sq (𝕜 := ℂ),start_norm] at hd
  change 0 ≤ (f 1).re - 2*(⟪start f,adjoint T Ω⟫_ℂ).re + ‖adjoint T Ω‖^2 at hd
  rw [hh] at hd
  linarith only [hd,h.mass]

attribute [local instance] Read.Align.closed

theorem compression [Nontrivial H] (hΩ : ‖Ω‖ = 1)
    (hY : Y ∈ M.commutant) (hε : 0 ≤ ε) (h : Close M Ω (Y Ω) ε) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ W ∈ M.commutant, Compression Ω Y ε t W := by
  let := CStarAlgebra.spectralOrder M.toStarSubalgebra
  let := CStarAlgebra.spectralOrderedRing M.toStarSubalgebra
  obtain ⟨g,hg,hg₁,hg₂⟩ := Read.Align.extension hΩ hε h
  obtain ⟨f,hf,h₁,h₂⟩ := Read.Align.dominates M.toStarSubalgebra.subtype hΩ hε hg hg₁ hg₂
  obtain ⟨l,hl⟩ := dilute M.toStarSubalgebra.subtype hΩ hf h₁ h₂ ht hu
  obtain ⟨W,hW,hw⟩ := hl.compress hΩ
    (fun a => VonNeumannAlgebra.mem_commutant_iff.mp hY a.val a.property)
  exact ⟨W,VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => hW ⟨a,ha⟩,hw⟩

omit [CompleteSpace H] in
theorem Compression.errors (h : Compression Ω Y ε t W) (hΩ : ‖Ω‖ = 1) :
    ‖Ω-W Ω‖^2 ≤ t*ε ∧ (expect Ω W).re - ‖W Ω‖^2 ≤ t*ε := by
  have he : ‖Ω-W Ω‖^2 = 1 - 2*(expect Ω W).re + ‖W Ω‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),hΩ,one_pow,expect_apply]
    rfl
  constructor
  · linarith only [he,h.loss,h.first Ω]
  linarith only [he,h.loss,sq_nonneg ‖Ω-W Ω‖]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
