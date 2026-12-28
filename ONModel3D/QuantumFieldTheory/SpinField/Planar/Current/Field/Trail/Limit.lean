module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Window

/-! Remove the auxiliary field only after the positive-field volume
limit. This avoids any assertion about the state selected by zero-field
periodic boundary conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side project)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h t Q : ℝ}

theorem charge_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => neutral (rotor L hh.le) (project L x) 0)
      atTop (𝓝 (Charge.kernel (state h) x)) := by
  simpa only [neutral,Split.triple,sq] using neutral_limit hh x

theorem neutral_upper (hh : 0 < h) (x : Site) :
    Charge.kernel (state h) x ≤ harmonic h ^ 2 + 2 * sine h x :=
  le_of_tendsto_of_tendsto' (charge_limit hh x)
    (((harmonic_limit hh).pow 2).add ((sine_limit hh x).const_mul 2))
    (fun _ => periodic_upper hh.le _)

theorem charge_removal (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    Tendsto (fun k => Charge.kernel (state k) x) (𝓝[>] 0) (𝓝 (Charge.kernel ν x)) := by
  have hb := state_of_free hν
  have he := stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  have ht := ((Bridge.continuous_fourPoint x x 0 0).tendsto _).comp
    (Kernel.removal (by decide) betaChi_pos hb.zero (ExternalField.unit 0))
  rw [he]
  simpa only [Function.comp_def,Bridge.fourPoint,Charge.kernel,sq,div_mul_div_comm,state] using ht

def sumPairs (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Finset Site) :=
  ∑ x ∈ F, ∑ y ∈ F, Charge.kernel ν (x-y)

/-- Upper moment bound in finite periodic volume, at fixed field and window. -/
def Fourth (hh : 0 < h) (F : Finset Site) (Q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
    expectation (rotor L hh.le) (duration F (project L) ^ 4) ≤ Q + ε

theorem window (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (ht : 0 < t)
    (F : Finset Site) (hq : Fourth hh F Q) :
    sumPairs (state h) F ≤ sumPairs ν F + (t * (F.card * (2 * harmonic h)) + Q / t^2) +
      (F.card:ℝ)^2 * harmonic h ^ 2 := by
  have hl (v : ℝ) (hv : 0 < v) := tendsto_finsetSum F fun x _ =>
    tendsto_finsetSum F fun y _ => charge_limit hv (x-y)
  have he : Tendsto (fun k => sumPairs (state k) F) (𝓝[>] 0) (𝓝 (sumPairs ν F)) :=
    tendsto_finsetSum F fun x _ => tendsto_finsetSum F fun y _ => charge_removal hν (x-y)
  refine ge_of_tendsto ((he.add_const _).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlim := ((hl k hk').add ((((harmonic_limit hh).const_mul 2).const_mul (F.card:ℝ)
    |>.const_mul t).add_const (Q/t^2))).add (((harmonic_limit hh).pow 2).const_mul ((F.card:ℝ)^2))
  refine le_of_tendsto_of_tendsto (hl h hh) (hlim.add_const ε) ?_
  filter_upwards [hq (ε * t^2) (by positivity)] with L hL
  have ht' := div_le_div_of_nonneg_right hL (sq_nonneg t)
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)] at ht'
  exact (periodic_window hh.le hk'.le ht F L).trans (by linarith only [ht'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
