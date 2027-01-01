module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An even affine fee is controlled by the centered quarter
norm. Apply it to a singleton pair and its conditioning region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

theorem centered (u : Cyclic L Ω) (v : Cyclic L.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (he : ∀ x, ‖x‖ = 1 → F (U x) = F x)
    (ha : Blend.Affine L Ω F) (h : Blend.Polynomial L Ω F C 31) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y ∈ L.commutant, ‖Y Ω‖ = 1 →
      |F (Y Ω) - F Ω| ≤ D * ‖Gap.average u v U Y‖ := by
  obtain ⟨w,_,_,hh⟩ := Row.vector u v ha hΩ h hc
  refine ⟨_,norm_nonneg w,fun Y hy hx => ?_⟩
  have h₀ := hh 1 (one_mem _)
  rw [one_apply_eq_self,Gap.start,star_one,one_mul,Scalar.test_one] at h₀
  have h₁ := hh _ (Pass.signed hy hl)
  have hv : U.conjStarAlgEquiv Y Ω = U (Y Ω) := by
    change U (Y (U.symm Ω)) = _
    rw [show U.symm Ω = Ω from U.symm_apply_eq.mpr hf.symm]
  rw [hv,he _ hx] at h₁
  refine le_trans (le_of_eq (congrArg abs ?_))
    ((Complex.abs_re_le_norm ⟪w,Gap.average u v U Y⟫_ℂ).trans (norm_inner_le_norm ..))
  rw [Gap.average,inner_sub_right,inner_smul_right,inner_add_right,
    show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re]
  linarith only [h₀,hh Y hy,h₁]

theorem flip (m : Parity.Bounded M Ω) (hf : U Ω = Ω)
    (hm : ∀ E, conjugate U (M E) = M E) (x : H) (hx : ‖x‖ = 1) :
    fee (M N) (M B) (M A) Ω (U x) = fee (M N) (M B) (M A) Ω x := by
  have hu := (U.norm_map x).trans hx
  have he (E : Finset ι) : Corner.Mix.reading (M E) (U x) Ω = Corner.Mix.reading (M E) x Ω := by
    rw [Corner.Mix.reading_unit hu,Corner.Mix.reading_unit hx]
    simpa only [hm,hf] using Corner.Shape.cost_conjugate U (M E) x Ω
  have hh : observed M (U x) N A B = observed M x N A B := by
    simpa only [hm,observed] using chargeAt_conjugate U hx (M N) (M (N ∪ B)) (M A)
  unfold observed at hh
  simp only [fee,Form.conditional,Form.information,Read.Mix.direction_unit hu,
    Read.Mix.direction_unit hx,hx,hu,← m.union,he,hh]

variable [TopologicalSpace.SeparableSpace H]

theorem pair (m : Parity.Bounded M Ω) (u : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (M E) = M E)
    (hS : M S ≤ L) (h : Cut test (· ⊆ S) N A B) (hd : Disjoint A B)
    (hg : Growth L Ω (M N) (M B) (M A) C 30) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y ∈ L.commutant, ‖Y Ω‖ = 1 →
      ∀ f, Restricted M (Y Ω) Ω test S f → |four f N A B| ≤ D * ‖Gap.average u v U Y‖ := by
  have hΩ := m.vacuum.unit
  have hi : join (join (M N) (M B)) (M A) ≤ L := by
    rw [← m.union,← m.union,Finset.union_assoc,Finset.union_comm B A,← Finset.union_assoc]
    exact (m.mono h.valid).trans hS
  obtain ⟨D,hD,hh⟩ := centered u v hΩ hf hl (flip m hf hm)
    (hg.affine hΩ (m.triple h.left h.right hd) hi) (hg.polynomial hΩ hc hi) (by positivity)
  refine ⟨D,hD,fun Y hy hx f t => ?_⟩
  have hz : fee (M N) (M B) (M A) Ω Ω = (observed M Ω N A B).toReal := by
    simp only [fee,Form.conditional,Form.information,Read.Mix.direction_unit hΩ,
      hΩ,one_pow,one_mul,Blend.vacuum_reading _ hΩ,add_zero,sub_zero,observed,m.union]
  rw [(t.prism (Window.tested hΩ ⟨Y,anti hS hy,rfl⟩)).reads h,hx,one_pow,one_mul,← hz]
  exact hh Y hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
