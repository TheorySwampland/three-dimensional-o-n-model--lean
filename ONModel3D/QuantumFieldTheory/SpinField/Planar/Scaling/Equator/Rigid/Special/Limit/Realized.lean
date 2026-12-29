module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Equivalence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Sparse
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial

/-! The same scalar correlation on a single table tests the full
measurement and the existence of one inversion patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table)
open Speed (spacing)
open Mesh
open ConformalFieldTheory (HasPatch Patch)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem patch_iff_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    HasPatch ν S ↔ ∃ μ ∈ clusterLaws ν S p, ∃ Δ, Scales μ Δ ∧ Conformal (Magnetic.kernel μ) Δ := by
  constructor
  · rintro ⟨η,Δ,hη,hs,h⟩
    obtain ⟨μ,hμ,he⟩ := competing_cluster hν hS hp hη
    obtain ⟨_,_,hr,hk,ha⟩ := Magnetic.reconstructs hν hS hp hμ
    have hs' : Scales μ Δ := by
      obtain ⟨c,e⟩ := he.symm
      rw [e]
      exact Collision.scales_adjust hs c
    exact ⟨μ,hμ,Δ,hs',(h.multiple he.symm).conformal hr hk ha hs'⟩
  rintro ⟨μ,hμ,Δ,hs,hc⟩
  obtain ⟨_,_,hr,hk,_⟩ := Magnetic.reconstructs hν hS hp hμ
  exact ⟨μ,Δ,cluster_competes hν hS hp hμ,hs,Patch.of_conformal hr.1 hk hc⟩

theorem realized (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ → ∀ j : Fin 3,
          let V := trajectory ν k hk D α κ A
          ∃ (T : Template (signal V)) (K t₀ : ℝ),
            (∀ u, T.X u = vector (spacing u) (V u) j) ∧ Table V T α κ ξ t₀ K ∧
            (∀ᶠ t in atTop, 0 ≤ raw ν V j t) ∧
            ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
              (Measured ν S p ↔ Tendsto (raw ν V j) atTop (𝓝 0)) ∧
              (HasPatch ν S ↔ ∀ ε > (0:ℝ), ∃ᶠ t in atTop, raw ν V j t < ε) := by
  obtain ⟨α,γ,D,hα,hα',hγ,hγ',hD,h⟩ := equivalence hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [h] with k hh
  intro hk A κ ξ hA hγA ha hs hξ hδ j V
  obtain ⟨T,K,t₀,hj,hw,hc⟩ := hh hk A κ ξ hA hγA ha hs hξ hδ j
  have hn : ∀ᶠ t in atTop, 0 ≤ raw ν V j t := by
    filter_upwards [raw_eq hν hw j hj] with t ht
    exact ht.symm ▸ sq_nonneg _
  refine ⟨T,K,t₀,hj,hw,hn,?_⟩
  intro S p hS hp
  rw [measured_iff hν hS hp,patch_iff_cluster hν hS hp]
  refine ⟨⟨fun hM => ?_,fun hz μ hμ => ?_⟩,⟨?_,fun hf => ?_⟩⟩
  · apply tendsto_of_seq_tendsto
    intro t ht
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    have hv : Vanishing (spacing ∘ t ∘ u) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.comp hu)
    obtain ⟨v,μ,hv',hl,_⟩ := probe_extract hν hS hp hv
    have hμ : μ ∈ clusterLaws ν S p := ⟨_,hv.subseq hv',hl.1⟩
    exact ⟨v,(hc hS hp ((ht.comp hu).comp hv'.tendsto_atTop) hl.1).1.mpr (hM μ hμ)⟩
  · obtain ⟨t,ht,hl⟩ := Observation.realization hμ
    exact (hc hS hp ht hl).1.mp (hz.comp ht)
  · rintro ⟨μ,hμ,hμ'⟩ ε hε
    obtain ⟨t,ht,hl⟩ := Observation.realization hμ
    exact ht.frequently (((hc hS hp ht hl).1.mpr hμ').eventually_lt_const hε).frequently
  · have hx (i : ℕ) : ∃ t : ℝ, i ≤ t ∧ 0 ≤ raw ν V j t ∧ raw ν V j t < 1 / ((i:ℝ)+1) := by
      obtain ⟨t,ht,ht',hz⟩ := ((hf (1/((i:ℝ)+1)) (by positivity)).and_eventually
        ((eventually_ge_atTop (i:ℝ)).and hn)).exists
      exact ⟨t,ht',hz,ht⟩
    choose t ht h₀ hz using hx
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    have hz' : Tendsto (raw ν V j ∘ t) atTop (𝓝 0) :=
      squeeze_zero h₀ (fun i => (hz i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
    obtain ⟨u,μ,hu,hl,_⟩ := probe_extract hν hS hp hv
    exact ⟨μ,⟨_,hv.subseq hu,hl.1⟩,
      (hc hS hp (ht'.comp hu.tendsto_atTop) hl.1).1.mp (hz'.comp hu.tendsto_atTop)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
