module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Raw

/-! Restriction of the projected period and response commutes with normalization. -/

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

def back (J : G ≃L[ℝ] E) (B : G →L[ℝ] E) : E →L[ℝ] G :=
  (Ring.inverse (J.symm.toContinuousLinearMap.comp B)).comp J.symm.toContinuousLinearMap

def response (J : G ≃L[ℝ] E) (P : ∀ s, T s → G →L[ℝ] E)
    (Y : ∀ r s, T s → G →L[ℝ] T r) (r s : ℝ) (z : T s) : E →L[ℝ] T r :=
  (Y r s z).comp (back J (P s z))

def feedback (J : G ≃L[ℝ] E) (P : ∀ s, T s → G →L[ℝ] E)
    (N : T 1 → G →L[ℝ] G) (z : T 1) : E →L[ℝ] E :=
  ((P 1 z).comp (N z)).comp (back J (P 1 z))

/-- The three unnormalized readings suffice for all restrictions. They are
taken before matrix inversion and before changing to the measured column. -/
theorem restricted {ρ : ℝ} (hρ : 0 < ρ) (J : G ≃L[ℝ] E)
    (h : ∀ᶠ z in 𝓝 (S.Z 0),
      (∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r, (S.R r).comp (A z) = Y r s (S.R s (S.L z))) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, S.P.comp (A z) = P s (S.R s (S.L z))) ∧
      M z = N (S.R 1 (S.L z))) :
    ∀ᶠ z in 𝓝 (S.Z 0), (Layer.calibrated S J A M).Compatible
      (operator S ρ (response J P Y) (feedback J P N)) z := by
  refine compatible (S := Layer.calibrated S J A M) hρ ?_
  filter_upwards [h] with z hz
  obtain ⟨ha,hp,hm⟩ := hz
  constructor
  · intro r hr s hs
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans hr.2⟩
    change (S.R r).comp ((A z).comp (back J (S.P.comp (A z)))) =
      (Y r s (S.R s (S.L z))).comp (back J (P s (S.R s (S.L z))))
    rw [← ContinuousLinearMap.comp_assoc,ha r hr s hs,hp s hs']
  · change ((S.P.comp (A z)).comp (M z)).comp (back J (S.P.comp (A z))) =
      feedback J P N (S.R 1 (S.L z))
    rw [hp 1 (right_mem_Ioc.mpr zero_lt_one),hm]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
