module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Null

/-! The mean-value step at a point away from every other position on one axis,
using the scalar collar estimate for the Newton potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L m : ℕ} {κ Λ : ℝ} {f : Fin N → ℝ} {p : Fin m → Space}
  {φ ψ : Space → ℝ} {u : Space}

open Metric Set
open Tensor (point_apply point_sub abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (laplacian compact_laplacian continuous_laplacian)
variable {W : ℕ → List (Label N)} {a : Fin 3} {ε : ℝ}

/-- Replace a magnetic leg by a small collar. -/
theorem Context.collar (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hW : Located i p W) (hε : 0 < ε) (hL : ‖u‖ + 2 * ε < L)
    (ha : ∀ k, 4 * ε < |u a - p k a|) :
    Tendsto (fun R => mean i j ν R (leg f (corner R u) :: W R) -
      test i j ν f W L R (fun x => collar ε (x - u))) atTop (𝓝 0) := by
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith [norm_nonneg u]
    exact_mod_cast this
  obtain ⟨κ,Λ,n,hκ,h1⟩ := hW
  obtain ⟨B,hB⟩ := exists_bump_weight hε hL1 u
  have hR0 : ∀ᶠ R : ℕ in atTop, 4 / ε ≤ (R:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ 2 / (R:ℝ) ≤ ε / 2 := by
    filter_upwards [hR0,eventually_ge_atTop 1] with R hR hR1
    have hR' : (0:ℝ) < R := by exact_mod_cast hR1
    refine ⟨hR1,?_⟩
    rw [div_le_iff₀ hε] at hR
    rw [div_le_iff₀ hR']
    linarith
  have h3 := fun (η : ℝ) (hη : 0 < η) => H.wave_quiet hf
    (v := bump ε u L) (a := a) (b := b) (c := u a) (d := u b + 7 / 4 * ε) (δ := 7 / 4 * ε)
    (D := ‖u‖ + 2 * ε) (B := B) hba.symm (by positivity) (by
      filter_upwards [h2] with R hR
      have hR' : (0:ℝ) < R := by exact_mod_cast hR.1
      refine ⟨hB R hR.1,fun x hx => ?_⟩
      have h4 := bump_region hε hR.1 (by linarith [hR.2]) hx
      have h5 (l : Fin 3) : |(x l : ℝ) - u l * R| ≤ 7 / 4 * ε * R := by
        have h6 := (abs_apply_le (point R x - u) l).trans h4
        rw [PiLp.sub_apply,point_apply,show (x l : ℝ) / R - u l = ((x l : ℝ) - u l * R) / R by
          field_simp,abs_div,Nat.abs_cast,div_le_iff₀ hR'] at h6
        exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) hR'.le)
      refine ⟨(norm_site_le hR.1 x).trans ?_,h5 a,?_⟩
      · gcongr
        linarith [norm_le_norm_sub_add (point R x) u]
      · have := (abs_le.mp (h5 b)).2
        linarith)
    (fun Λ η hη => potential_bump H.state H.ne H.free.newton hε hL (by linarith) Λ hη)
    n (κ := min κ (7 / 4 * ε)) (Λ := Λ) (by positivity) (min_le_right _ _) hη
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [h3 (η / 2) (half_pos hη),h1,h2] with R hh ⟨hn,hW,hp⟩ ⟨hR,hεR⟩
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  rw [Real.dist_eq,sub_zero,← probe_site,test_eq,← map_sub]
  refine (hh _ hn (hW.mono (min_le_left _ _) le_rfl) (fun d hd => ?_)).trans_lt (half_lt_self hη)
  obtain ⟨k,hk⟩ := hp d hd
  have h4 := corner_coord hR (p k) a
  have h5 : 4 * ε * R < |p k a * R - u a * R| := by
    rw [← sub_mul,abs_mul,Nat.abs_cast,abs_sub_comm]
    exact mul_lt_mul_of_pos_right (ha k) hr
  have h6 := abs_sub_le (p k a * R) (corner R (p k) a) (u a * R)
  rw [abs_sub_comm (p k a * R) (corner R (p k) a : ℝ)] at h6
  rw [div_le_iff₀ hr] at hεR
  rw [hk]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
