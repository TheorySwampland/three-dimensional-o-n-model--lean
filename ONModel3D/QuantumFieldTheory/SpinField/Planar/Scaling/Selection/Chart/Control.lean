module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Back

/-! The normalized control equations have the same single loss in the table parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter Set Selection.Path
open Residue (ReferenceData)
open scoped Topology

variable {X E V U G : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {ρ K : ℝ}
    {F : ∀ r s, T s → E →L[ℝ] T r} {B : T 1 → E →L[ℝ] E}

variable {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {J : G ≃L[ℝ] E}
    {Y : ∀ r s, T s → G →L[ℝ] T r}
    {P : ∀ s, T s → G →L[ℝ] E} {N : T 1 → G →L[ℝ] G}

variable [CompleteSpace E] [CompleteSpace G] [∀ s, CompleteSpace (T s)]

def center (S : ReferenceData X E V U T) (s : ℝ) := S.R s (S.L (S.Z 0))

/-- Check all bounds at the unnormalized center. The restriction parameter only
appears in the given linear loss on the unprojected response. -/
theorem control (hρ : 0 < ρ) (hK : ‖J.toContinuousLinearMap‖ ≤ K)
    (hY : ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r,
      Majorant (Y r s) (center S s) ρ (K / (r-s)) ∧ ‖Y r s (center S s)‖ ≤ K / (r-s))
    (hP : ∀ s ∈ Ioc (0:ℝ) 1,
      Majorant (P s) (center S s) ρ K ∧ P s (center S s) = J.toContinuousLinearMap)
    (hN : Majorant N (center S 1) ρ K) (hn : ‖N (center S 1)‖ ≤ K) :
    ∃ a > (0:ℝ), ∃ C, (operator S a (response J P Y) (feedback J P N)).Bounds C := by
  obtain ⟨C,_,δ,hδ,hb⟩ := back_bound J
  let D := C*(5*K+1)
  have hK' := (norm_nonneg _).trans hK
  refine ⟨_,radius_pos hρ hδ hK',max (2*(5*K)*D) (2*(2*(5*K)*(5*K))*D),?_,?_⟩
  · intro r hr s hs z hz
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans hr.2⟩
    have ha := hY r hr s hs
    have hp := hP s hs'
    change z ∈ Metric.ball (center S s) (radius ρ δ K) at hz
    obtain ⟨hx,hd⟩ := radius_bounds hz
    have h₁ := ha.1.bound ha.2 hx hd
    have h₂ := back_comp hb hp.1 hp.2 hK hz
    have h := h₁.chain h₂
    refine ⟨h.differentiable,h.derivative.trans ?_⟩
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.2.le))
    unfold D
    exact le_of_eq (by ring)
  intro z hz
  have hp := hP 1 (right_mem_Ioc.mpr zero_lt_one)
  change z ∈ Metric.ball (center S 1) (radius ρ δ K) at hz
  obtain ⟨hx,hd⟩ := radius_bounds hz
  have h₁ := hp.1.bound (by rw [hp.2]; exact hK) hx hd
  have h₂ := back_comp hb hp.1 hp.2 hK hz
  have h₃ := (h₁.chain (hN.bound hn hx hd)).chain h₂
  exact ⟨h₃.differentiable,h₃.derivative.trans (le_max_right _ _)⟩

theorem controlled (hρ : 0 < ρ) (hK : ‖J.toContinuousLinearMap‖ ≤ K)
    (hY : ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r,
      Majorant (Y r s) (center S s) ρ (K / (r-s)) ∧ ‖Y r s (center S s)‖ ≤ K / (r-s))
    (hP : ∀ s ∈ Ioc (0:ℝ) 1,
      Majorant (P s) (center S s) ρ K ∧ P s (center S s) = J.toContinuousLinearMap)
    (hN : Majorant N (center S 1) ρ K) (hn : ‖N (center S 1)‖ ≤ K)
    (h : ∀ᶠ z in 𝓝 (S.Z 0),
      (∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r, (S.R r).comp (A z) = Y r s (S.R s (S.L z))) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, S.P.comp (A z) = P s (S.R s (S.L z))) ∧
      M z = N (S.R 1 (S.L z))) :
    ∃ op : Operator E T, (∃ C, op.Bounds C) ∧
      ∀ᶠ z in 𝓝 (S.Z 0), (Layer.calibrated S J A M).Compatible op z := by
  obtain ⟨_,ha,hb⟩ := control hρ hK hY hP hN hn
  exact ⟨_,hb,restricted ha J h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
