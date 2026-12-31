module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Schedule
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unperturbed angular orbit of a self-adjoint observer.
Strong approximation at zero already controls the entire closed
strip on the vacuum, including the opposite edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

variable {A B : ℂ → H →L[ℂ] H} {C : H →L[ℂ] H}
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

theorem equal_edges (hA : Orbit h h' A) (ha : IsSelfAdjoint (A 0)) (t : ℝ) :
    ‖A (t + π * Complex.I) Ω‖ = ‖A 0 Ω‖ := by
  rw [add_comm,hA.move,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show (unitary S₀ t).symm Ω = Ω from
      (unitary S₀ t).symm_apply_eq.mpr (unitary_vacuum h h' t).symm,
    LinearIsometryEquiv.norm_map,half_push hA,ha.star_eq,
    Conjugation.push_apply,modularConjugation_vacuum h h',LinearIsometryEquiv.norm_map]

theorem strip_bound (hA : Orbit h h' A) (ha : IsSelfAdjoint (A 0)) (hα : α ∈ Icc 0 π) :
    ‖A (α * Complex.I) Ω‖ ≤ ‖A 0 Ω‖ := by
  have hd := hA.entire.clm_apply (differentiable_const Ω)
  obtain ⟨K,_,hk⟩ := hA.bounded
  have hl (t : ℝ) : ‖A t Ω‖ ≤ ‖A 0 Ω‖ := by
    rw [hA.real_vacuum]
    exact (unitary S₀ t).norm_map _ |>.le
  have he := three_lines (f := fun z => A z Ω) pi_pos hd.differentiableOn
    hd.continuous.continuousOn ⟨K*‖Ω‖,fun z hz hz' => (A z).le_of_opNorm_le (hk z ⟨hz,hz'⟩) _⟩
    hl (fun t => (equal_edges hA ha t).le) (z := α * Complex.I)
    (by simpa using hα.1) (by simpa using hα.2)
  by_cases hz : ‖A 0 Ω‖ = 0
  · rcases eq_or_lt_of_le hα.1 with rfl|ht
    · simp
    have hh : ((α:ℂ) * Complex.I).im / π ≠ 0 := by simpa using (div_pos ht pi_pos).ne'
    rw [hz,Real.zero_rpow hh,mul_zero] at he
    exact he.trans_eq hz.symm
  rwa [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)),sub_add_cancel,Real.rpow_one] at he

theorem strip_dist (hA : Orbit h h' A) (hB : Orbit h h' B)
    (ha : IsSelfAdjoint (A 0)) (hb : IsSelfAdjoint (B 0)) (hα : α ∈ Icc 0 π) :
    dist (A (α * Complex.I) Ω) (B (α * Complex.I) Ω) ≤ dist (A 0 Ω) (B 0 Ω) := by
  have hD : Orbit h h' (fun z => A z - B z) :=
    ⟨hA.entire.sub hB.entire,fun z => sub_mem (hA.mem _) (hB.mem _),
      fun t z => by rw [hA.move,hB.move,map_sub]⟩
  simp only [dist_eq_norm]
  exact strip_bound hD (ha.sub hb) hα

theorem reference {Y : ℕ → ℂ → H →L[ℂ] H}
    (hY : ∀ k, Orbit h h' (Y k)) (hs : ∀ k, IsSelfAdjoint (Y k 0))
    (hy : Tendsto (fun k => Y k 0 Ω) atTop (𝓝 (C Ω))) :
    ∃ ζ : ℝ → H, Continuous ζ ∧ ζ 0 = C Ω ∧
      ∀ s ∈ Icc 0 π, Tendsto (fun k => Y k (s * Complex.I) Ω) atTop (𝓝 (ζ s)) := by
  let q (s : ℝ) := max 0 (min s π)
  have hq (s) : q s ∈ Icc 0 π := ⟨le_max_left _ _,max_le pi_pos.le (min_le_right _ _)⟩
  let Z (k : ℕ) (s : ℝ) := Y k (q s * Complex.I) Ω
  have hu (s k l) : dist (Z k s) (Z l s) ≤ dist (Y k 0 Ω) (Y l 0 Ω) :=
    strip_dist (hY k) (hY l) (hs k) (hs l) (hq s)
  have hc (s) : CauchySeq fun k => Z k s := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    exact squeeze_zero (fun _ => dist_nonneg) (fun p => hu s p.1 p.2)
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hy.cauchySeq)
  choose ζ hζ using fun s => cauchySeq_tendsto_of_complete (hc s)
  have he : TendstoUniformly Z ζ atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with k hk s
    rw [dist_comm]
    exact lt_of_le_of_lt (le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hζ s))
      (tendsto_const_nhds.dist hy) (.of_forall (hu s k))) hk
  have hz (s) (hs : s ∈ Icc 0 π) : Tendsto (fun k => Y k (s * Complex.I) Ω) atTop (𝓝 (ζ s)) := by
    simpa only [Z,q,min_eq_left hs.2,max_eq_right hs.1] using hζ s
  refine ⟨ζ,he.continuous (.of_forall fun k => ?_),?_,hz⟩
  · exact ((hY k).entire.continuous.comp (show Continuous fun s => (q s:ℂ) * Complex.I by
      unfold q; fun_prop)).clm_apply continuous_const
  exact tendsto_nhds_unique (by simpa using hz 0 ⟨le_rfl,pi_pos.le⟩) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
