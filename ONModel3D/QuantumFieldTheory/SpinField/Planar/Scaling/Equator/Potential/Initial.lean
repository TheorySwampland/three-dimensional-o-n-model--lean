module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Retreat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Bound
import Mathlib.Tactic.Linarith

/-! A fixed first angle and the local power table bound the raw diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B z : ℝ} {b : ℕ → ℝ}
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

theorem Sector.mixture_le (h : Sector M U B) (hi : Inner M ρ B) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ B) (x y : ℝ) :
    mixture M ρ u x y ≤ M v x y := by
  have hbound : ∀ᵐ r ∂ρ, M (u * r) x y ≤ M v x y := by
    filter_upwards [hi.support] with r hr
    have hle := (mul_le_of_le_one_right hu.le hr.2).trans huv
    exact h.order x y ⟨mul_pos hu hr.1, hle.trans hv⟩ ⟨hu.trans_le huv, hv⟩ hle
  simpa only [mixture, integral_const, probReal_univ, one_smul] using
    integral_mono_ae (hi.integrable u ⟨hu, huv.trans hv⟩ x y) (integrable_const _) hbound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ} {R : ℝ} {T : ℕ → ℝ → ℝ}
  {W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

/-- An average centered R units earlier lies below the terminal raw
diagonal plus the cost of two backward legs. -/
theorem Sector.diagonal (h : Sector M U B) (hi : Inner M ρ B)
    (hb : Aperture b B) (hz : Real.exp z ≤ B)
    (hl : LabelAverage (mixture M ρ ∘ opening z) T μ x y R) (ht : Ceiling T)
    (hv : Variation (M ∘ b) G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hw : ∀ k u v, 0 ≤ W k u v)
    (hu : ∃ A, ∀ᶠ s in atTop, M (b 0) s s ≤ A)
    (hn : ∃ L, ∀ᶠ s in atTop, retreat G (2 * R) s ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ Diagonal (M ∘ b) C := by
  obtain ⟨D, _, hd⟩ := ht
  obtain ⟨A, hA⟩ := hu
  obtain ⟨L, hL⟩ := hn
  refine ⟨max |A| (D + Real.pi * L), (abs_nonneg A).trans (le_max_left _ _), ?_⟩
  refine .of_forall fun j => ?_
  obtain ⟨k, hk, hc, hf⟩ := (hl.average.and (hd.and
    (((opening_valid hz).small.mono_right nhdsWithin_le_nhds).eventually_le_const
      (hb.valid j).1))).exists
  have hs : Tendsto (fun s : ℝ => s - R) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-R) tendsto_id
  filter_upwards [hA, hL, hs.eventually hk, hs.eventually hc] with s h₁ h₂ h₃ h₄
  have hcost : T k (s - R) ≤ M (b j) s s + Real.pi * L := by
    rw [h₃.2]
    have hwin (u : ℝ) (hu : |u| ≤ R) : u - R ∈ Icc (-(2 * R)) 0 :=
      ⟨by linarith only [(abs_le.mp hu).1], sub_nonpos.mpr (abs_le.mp hu).2⟩
    have he : ∀ᵐ r ∂μ, (mixture M ρ ∘ opening z) k (s - R + x r) (s - R + y r) ≤
        M (b j) s s + Real.pi * L := by
      filter_upwards [hl.support] with r hr
      refine (h.mixture_le hi (Real.exp_pos _) hf (hb.valid j).2 _ _).trans ?_
      rw [sub_add_eq_add_sub, sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc]
      exact (hv.retreat_bound ho hw j (hwin _ hr.1) (hwin _ hr.2) s).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le))
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae h₃.1 (integrable_const _) he
  refine abs_le.mpr ⟨?_, (h.samples hb 0 j (Nat.zero_le _) s s).trans
    (h₁.trans ((le_abs_self _).trans (le_max_left _ _)))⟩
  refine (neg_le_neg (le_max_right _ _)).trans ?_
  change -(D + Real.pi * L) ≤ M (b j) s s
  linarith only [hcost, (abs_le.mp h₄).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
