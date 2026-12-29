module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! A single physical observable for all choices of probe. One sparse
zero subsequence supplies an inversion patch. Sparse zeros near each
cluster supply the full high-order magnetic measurement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (Raw signal vector)
open Peak.Wall (Table Template terminal)
open Speed (spacing)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {V : ℝ → Raw} {j : Fin 3}

open ConformalFieldTheory (HasPatch Patch)

theorem sparse (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ), 0 < D ∧ Parameters α κ ∧ 1 < A ∧
      let V := trajectory ν k hk D α κ A
      (∀ᶠ t in atTop, 0 ≤ raw ν V j t) ∧
      ((∀ ε > (0:ℝ), ∃ᶠ t in atTop, raw ν V j t < ε) →
        ∀ {S : LatticeFamily}, IsRawField S → HasPatch ν S) ∧
      ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
        (∀ μ ∈ clusterLaws ν S p, ∀ U ∈ 𝓝 μ, ∀ ε > (0:ℝ),
          ∃ᶠ a : Spacing in atBot, law ν S (probeUnit ν S p) a ∈ U ∧
            raw ν V j (-Real.log a.val) < ε) → Measured ν S p := by
  obtain ⟨k,hk,D,α,κ,A,hD,ha,hA,hn,h⟩ := wall hν j
  let V := trajectory ν k hk D α κ A
  refine ⟨k,hk,D,α,κ,A,hD,ha,hA,hn,?_,?_⟩
  · intro hh S hS
    have hx (i : ℕ) : ∃ t : ℝ, i ≤ t ∧ 0 ≤ raw ν V j t ∧ raw ν V j t < 1 / ((i:ℝ)+1) := by
      obtain ⟨t,ht,ht',hz⟩ := ((hh (1/((i:ℝ)+1)) (by positivity)).and_eventually
        ((eventually_ge_atTop (i:ℝ)).and hn)).exists
      exact ⟨t,ht',hz,ht⟩
    choose t ht h₀ hz using hx
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    have hz' : Tendsto (raw ν V j ∘ t) atTop (𝓝 0) :=
      squeeze_zero h₀ (fun i => (hz i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
    obtain ⟨u,μ,hu,hl,_⟩ := probe_extract hν hS plateau_ne_zero hv
    have hμ : μ ∈ clusterLaws ν S plateau := ⟨_,hv.subseq hu,hl.1⟩
    obtain ⟨hs,hc⟩ := h hS plateau_ne_zero (ht'.comp hu.tendsto_atTop) hl.1
      (hz'.comp hu.tendsto_atTop)
    obtain ⟨_,_,hr,hm,_⟩ := Magnetic.reconstructs hν hS plateau_ne_zero hμ
    exact ⟨μ,_,cluster_competes hν hS plateau_ne_zero hμ,hs,Patch.of_conformal hr.1 hm hc⟩
  intro S p hS hp hv
  refine (measured_iff hν hS hp).mpr fun μ hμ => ?_
  obtain ⟨t,ht,hl,hz⟩ := visit hν hS hp hn (hv μ hμ)
  exact ⟨_,h hS hp ht hl hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
