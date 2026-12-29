module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar

/-! A variable local record yields a normalized strong vector in the
unit contact shell. The hypothesis is on the record subsequence itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q}

open StatisticalMechanics
variable {p : Ultrafilter ℕ} {Δ ρ K M : ℝ} {r : ℕ → ℕ}

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hs : Scales Q Δ) (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) :
    ∃ v : Magnetic Q, Germ 1 v ∧ ‖v‖ = 1 ∧ StrongOn hS f h.pos p
      (fun i => source ν (u i) (X i)) v := by
  have hy := stage_approximation hν hρ hr hK hM ht hm ha
  obtain ⟨v,_,hv⟩ := compact hν hS hf h.strict.tendsto_atTop h.limit.1 hk hs hy
  have hg := germ hν hS hf h hk hs hy hv
  simp only [stage_source] at hv
  refine ⟨v,hg,tendsto_nhds_unique (hv.norm h.limit.1 hk) ?_,hv⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ha] with i hi hi'
  exact (hi'.source_norm hK hM hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable
end
