module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Entropy

/-! Restricting both wall priors to a good input set preserves their
continuity relative to the restricted reference. The mass terms of the
restricted relative entropy are retained explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

namespace Prior

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {G : Set Z} (p q : Prior ρ)

def share (G : Set Z) := ∫ z in G, p.d z ∂ρ

theorem share_mem (G : Set Z) : p.share G ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun z => (p.pos z).le, (setIntegral_le_integral p.integrable
    (ae_of_all _ fun z => (p.pos z).le)).trans_eq p.mass⟩

theorem share_add (hG : MeasurableSet G) : p.share G + p.share Gᶜ = 1 :=
  (integral_add_compl hG p.integrable).trans p.mass

theorem share_pos (h : ρ G ≠ 0) : 0 < p.share G := by
  rw [share, integral_pos_iff_support_of_nonneg (fun z => (p.pos z).le) p.integrable.restrict]
  have he : Function.support p.d = Set.univ := eq_univ_of_forall fun z => (p.pos z).ne'
  rw [he, Measure.restrict_apply_univ]
  exact pos_iff_ne_zero.mpr h

def given (h : ρ G ≠ 0) : Prior (ρ.restrict G) where
  d z := p.d z / p.share G
  cont := p.cont.div_const _
  pos z := div_pos (p.pos z) (p.share_pos h)
  mass := by rw [integral_div, ← share, div_self (p.share_pos h).ne']

theorem recover (h : ρ G ≠ 0) (z : Z) :
    p.share G * (p.given h).d z = p.d z :=
  mul_div_cancel₀ _ (p.share_pos h).ne'

theorem input_cost (h : ρ G ≠ 0) :
    divergence (ρ.restrict G) p.d q.d =
      p.share G * divergence (ρ.restrict G) (p.given h).d (q.given h).d +
      delta (p.share G) (q.share G) := by
  have ht := integral_scale (p.share_pos h) (q.share_pos h)
    (p.given h).cont (q.given h).cont (p.given h).pos (q.given h).pos
    (p.given h).mass (q.given h).mass
  simp_rw [recover] at ht
  exact ht

theorem split (hG : MeasurableSet G) :
    divergence ρ p.d q.d =
      divergence (ρ.restrict G) p.d q.d + divergence (ρ.restrict Gᶜ) p.d q.d :=
  (integral_add_compl hG ((continuous_delta p.cont q.cont p.pos q.pos).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem drop_branch (h : ρ G ≠ 0) :
    p.share G * divergence (ρ.restrict G) (p.given h).d (q.given h).d ≤
      divergence (ρ.restrict G) p.d q.d := by
  rw [p.input_cost q h]
  exact le_add_of_nonneg_right (delta_nonneg (p.share_pos h) (q.share_pos h))

theorem out_scale {X : Type} (k : Z → X → ℝ) (x : X) (h : ρ G ≠ 0) :
    (∫ z in G, p.d z * k z x ∂ρ) = p.share G * (p.given h).out k x := by
  rw [out, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [← mul_assoc, recover])

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
