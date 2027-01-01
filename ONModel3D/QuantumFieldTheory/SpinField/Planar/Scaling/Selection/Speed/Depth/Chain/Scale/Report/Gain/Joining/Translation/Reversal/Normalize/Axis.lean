module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Input

/-! Cancel the same vacuum for both panels. The empty-domain experiment requires no rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t α : ℂ} {s : ℝ}
    {g f : Finset Site → ℂ} {Q G : ℂ → Finset Site → ℂ}
    {u : ℝ → Finset Site → ℂ} {a : ℝ → ℂ}

def Match (U : Finset Site) (a : ℝ → ℂ) (u : ℝ → Finset Site → ℂ)
    (G : ℂ → Finset Site → ℂ) :=
  ∀ X ⊆ U, ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ)^X.card * u x X = a x * ((x:ℂ)^X.card * G x X)

theorem Match.sum (h : Match U a u G) :
    ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) U = a x * evaluate (x:ℂ) (G x) U := by
  filter_upwards [(eventually_all_finset U.powerset).mpr
    (fun X hX => h X (mem_powerset.mp hX))] with x hx
  exact lifted fun X hX => hx X (mem_powerset.mpr hX)

theorem Match.empty (h : Match U a u G) (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0) : ∀ᶠ x : ℝ in 𝓝 0, G x ∅ = 1 := by
  filter_upwards [h ∅ (empty_subset _),he,hn] with x hx he' hn'
  apply mul_left_cancel₀ hn'
  simpa [he'] using hx.symm

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)
    {p : Factor} {v : ℝ → Finset Site → ℂ} {L : ℂ → Finset Site → ℂ}

theorem effective_eq (hQ : ∀ z, Q z ∅ = 1) (hp : p.val = total Z.zone Q) :
    effective Z p = p.val := by
  funext z
  rcases eq_empty_or_nonempty Z.zone with hz|hz
  · simp [effective,hp,total,hz,hQ]
  exact ite_eq_left hz

variable [Fintype A] [Nonempty A]

theorem real_input (F : Test A) (hp : ∀ᶠ x : ℝ in 𝓝 0, a x * effective Z p x = 1)
    (h₀ : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x)
    (hu : ∀ᶠ x : ℝ in 𝓝 0, Z.partition x = evaluate (x:ℂ) (u x) Z.zone)
    (hv : ∀ᶠ x : ℝ in 𝓝 0, numerator Z F x = evaluate (x:ℂ) (v x) Z.zone)
    (hg : Match Z.zone a u G) (hl : Match Z.zone a v L) :
    ∀ᶠ x : ℝ in 𝓝 0, Input (tilt Z p) F x (G x) (L x) := by
  have hn : ∀ᶠ x : ℝ in 𝓝 0, a x ≠ 0 := hp.mono fun _ hx =>
    left_ne_zero_of_mul (hx.trans_ne one_ne_zero)
  filter_upwards [hp,hg.empty h₀ hn,hu,hv,hg.sum,hl.sum] with x hx he h₁ h₂ h₃ h₄
  refine ⟨he,?_,?_⟩
  · rw [partition,h₁,h₃,← mul_assoc,mul_comm _ (a x),hx,one_mul]
    rfl
  change numerator (tilt Z p) F x = _
  rw [numerator_scale,h₂,h₄,← mul_assoc,mul_comm _ (a x),hx,one_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
