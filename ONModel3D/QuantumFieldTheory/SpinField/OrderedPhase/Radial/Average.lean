module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Mixture
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The product of the two direction laws at fixed radii. The normalizers are
positive on the closed cube, including its boundary. See the two-window
comparison in embedding/association/longitudinal.md, lines 33–38. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E]

namespace Graph

variable (S : Graph V E) (P Q : Sector)

def mass (u : V → I) :=
  normalizer P.μ P.dir S.x S.y S.J S.h u *
    normalizer Q.μ Q.dir S.x S.y S.K S.g (otherBlock u)

theorem mass_partition : BlockPartition (S.mass P Q) :=
  (P.good S.x S.y S.hJ S.hh).partition.combine (Q.good S.x S.y S.hK S.hg).partition

theorem scale_partition {c : ℝ} (hc : 0 < c) : BlockPartition (fun u => c * S.mass P Q u) := by
  have h := S.mass_partition P Q
  refine ⟨h.continuous.const_mul c, fun u => mul_pos hc (h.pos u), fun u v => ?_⟩
  rw [mul_mul_mul_comm, mul_mul_mul_comm c _ c]
  exact mul_le_mul_of_nonneg_left (h.lattice u v) (mul_self_nonneg _)

def conditional (H : (V → Coords) → ℝ) (u : V → I) : ℝ :=
  average P.μ P.dir S.x S.y S.J S.h
    (fun a => average Q.μ Q.dir S.x S.y S.K S.g (fun b => H (sample P Q u a b))
      (otherBlock u)) u

theorem conditional_const (u : V → I) (r : ℝ) :
    S.conditional P Q (fun _ => r) u = r := by
  have hp := (P.good S.x S.y S.hJ S.hh).partition.pos u
  have hq := (Q.good S.x S.y S.hK S.hg).partition.pos (otherBlock u)
  simp only [conditional, average, integral_const_mul]
  unfold normalizer at hp hq ⊢
  simp only [mul_div_cancel_right₀ _ hq.ne', mul_div_cancel_right₀ _ hp.ne']

theorem conditional_mul_mass (H : (V → Coords) → ℝ) (u : V → I) :
    S.conditional P Q H u * S.mass P Q u =
      ∫ a, ∫ b, H (sample P Q u a b) * S.boltzmann (sample P Q u a b)
        ∂Measure.pi fun _ => Q.μ ∂Measure.pi fun _ => P.μ := by
  have hp := (P.good S.x S.y S.hJ S.hh).partition.pos u
  have hq := (Q.good S.x S.y S.hK S.hg).partition.pos (otherBlock u)
  rw [conditional, average, mass, ← mul_assoc, div_mul_cancel₀ _ hp.ne', ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with a
  rw [average, mul_right_comm, div_mul_cancel₀ _ hq.ne', ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with b
  rw [S.boltzmann_sample]
  ring

theorem continuous_conditional {H : (V → Coords) → ℝ} (hH : Continuous H) :
    Continuous (S.conditional P Q H) := by
  let W (u : V → I) (z : (V → P.Ω) × (V → Q.Ω)) :=
    H (sample P Q u z.1 z.2) * S.boltzmann (sample P Q u z.1 z.2)
  have hs : Continuous (fun z : (V → I) × ((V → P.Ω) × (V → Q.Ω)) =>
      sample P Q z.1 z.2.1 z.2.2) := by
    exact continuous_pi fun v => (continuous_assemble P Q).comp
      (((continuous_apply v).comp continuous_fst).prodMk
        ((((continuous_apply v).comp continuous_fst).prodMk
          ((continuous_apply v).comp continuous_snd)).comp continuous_snd))
  have hw : Continuous (Function.uncurry W) := (hH.mul S.continuous_boltzmann).comp hs
  let μ := (Measure.pi fun _ : V => P.μ).prod (Measure.pi fun _ : V => Q.μ)
  have hI : Continuous (fun u => ∫ z, W u z ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := W) hw isCompact_univ
  have hm := S.mass_partition P Q
  convert hI.div hm.continuous (fun u => (hm.pos u).ne') using 1
  funext u
  rw [Pi.div_apply, eq_div_iff (hm.pos u).ne', S.conditional_mul_mass]
  have hu : Continuous (W u) := hw.comp (continuous_const.prodMk continuous_id)
  exact (integral_prod (W u)
    (hu.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))).symm

end Graph

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
