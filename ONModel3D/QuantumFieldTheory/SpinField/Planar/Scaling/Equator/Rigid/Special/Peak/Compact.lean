module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

/-! Choose the physical scales before any magnetic limit.
Each late table serves both the local square estimate and selection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table terminal)
open Peak.Curvature (Signal)
open Speed (spacing)
open Mesh

open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem concrete (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A ξ : ℝ), 0 < D ∧ Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
      let V := trajectory ν k hk D α κ A
      Discrete.Common.TensorWindow V ξ ∧
      ∀ j : Fin 3, ∃ (T : Template (signal V)) (K : ℝ),
        (∀ u, T.X u = vector (spacing u) (V u) j) ∧
        (∀ᶠ t in atTop, signal V t = 3 * prediction (T.X t) (terminal t)) ∧
        ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
          let Y := law ν S (probeUnit ν S p) ∘ spacing
          ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K ∧
            Signal Y (primaryLaws ν S p) (signal V) t₀ K ∧
            (∀ ρ : ℝ, 0 ≤ ρ → ρ < η → ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
              Speed.Bound (Speed.exponential (signal V) t₀ ρ) β
                (measurement ν S p i ∘ spacing)) ∧
            ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (Y ∘ t) atTop (𝓝 μ) →
              (Tendsto (raw ν V j ∘ t) atTop (𝓝 0) ↔ μ ∈ primaryLaws ν S p) := by
  obtain ⟨α,γ,D,hα,hα',hγ,hγ',hD,h⟩ := monitor hν
  obtain ⟨k,hh,hk⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  let A := 2 / γ
  let κ := γ / 12
  have hA : 0 < A := by unfold A; positivity
  have hAγ : 1 < A*γ := by rw [show A*γ = 2 from div_mul_cancel₀ _ hγ.ne']; norm_num
  have hκ : Parameters α κ :=
    ⟨hα,hα'.le,by unfold κ; positivity,by unfold κ; linarith only [hγ']⟩
  have hs : κ*A*3 < 1 := by unfold κ A; field_simp; norm_num
  let ξ := (1/200 * (α/20) * κ) / 2
  have hξ : 0 < ξ := by unfold ξ κ; positivity
  have hδ : ξ < 1/200 * (α/20) * κ := half_lt_self (by unfold κ; positivity)
  exact ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hAγ.trans_le (mul_le_of_le_one_right hA.le hγ'),hs,hξ,hδ,
    hh hk A κ ξ hA hAγ hκ hs hξ hδ⟩

theorem primary_closed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : IsClosed (primaryLaws ν S p) := by
  obtain ⟨k,hk,D,α,κ,A,ξ,_,_,_,_,_,_,_,h⟩ := concrete hν
  let V := trajectory ν k hk D α κ A
  obtain ⟨T,K,hj,_,hw⟩ := h 0
  obtain ⟨η,_,hh⟩ := hw hS hp
  obtain ⟨t₀,ht,_,_,hc⟩ := hh.exists
  obtain ⟨B,hB⟩ := raw_cap hν ht 0 hj
  refine isClosed_of_closure_subset ?_
  intro μ hμ
  have hv : ∀ U ∈ 𝓝 μ, ∀ ε > (0:ℝ), ∃ᶠ a : Spacing in atBot,
      law ν S (probeUnit ν S p) a ∈ U ∧ raw ν V 0 (-Real.log a.val) < ε := by
    intro U hU ε hε
    obtain ⟨W,hsub,ho,hm⟩ := mem_nhds_iff.mp hU
    obtain ⟨Q,hW,hQ⟩ := mem_closure_iff.mp hμ W ho hm
    obtain ⟨t,htt,hY⟩ := Observation.realization hQ.1
    have hz := (hc htt hY).mpr hQ
    refine (Observation.tendsto_spacing.comp htt).frequently (Eventually.frequently ?_)
    filter_upwards [hY.eventually_mem (ho.mem_nhds hW),hz.eventually_lt_const hε] with i hi h'
    refine ⟨hsub hi,?_⟩
    simpa only [Function.comp_apply,spacing,Real.log_exp,neg_neg] using! h'
  obtain ⟨t,htt,hY,hz⟩ := visit hν hS hp (hB.mono fun _ hu => hu.1) hv
  exact (hc htt hY).mp hz

theorem primary_compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : IsCompact (primaryLaws ν S p) :=
  (clusterLaws_compact hν hS hp).of_isClosed_subset (primary_closed hν hS hp)
    (fun _ h => h.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
