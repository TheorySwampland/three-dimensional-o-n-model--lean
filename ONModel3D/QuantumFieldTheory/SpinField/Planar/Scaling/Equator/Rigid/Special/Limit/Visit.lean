module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity

/-! A nonconformal magnetic law has a neighborhood on which every
sufficiently fine realization has a uniformly positive reflected
divergence reading. This uses the same physical scale as the visit. -/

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

variable {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

theorem visit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : ∀ᶠ t in atTop, 0 ≤ raw ν V j t)
    (hv : ∀ U ∈ 𝓝 μ, ∀ ε : ℝ, 0 < ε → ∃ᶠ a : Spacing in atBot,
      law ν S (probeUnit ν S p) a ∈ U ∧ raw ν V j (-Real.log a.val) < ε) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) ∧
      Tendsto (raw ν V j ∘ t) atTop (𝓝 0) := by
  let Y := law ν S (probeUnit ν S p)
  let L := atBot ⊓ comap Y (𝓝 μ)
  let B (a : Spacing) := raw ν V j (-Real.log a.val)
  have : L.IsCountablyGenerated := Orbit.visit_countablyGenerated hν hS hp μ
  have ht : Tendsto (fun a : Spacing => -Real.log a.val) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_spacing_zero,.of_forall fun a => a.property⟩))
  have : (L ⊓ comap B (𝓝 0)).NeBot := by
    refine inf_neBot_iff.mpr ?_
    intro A hA C hC
    obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_inf_iff_superset.mp hA
    obtain ⟨U,hU,hsub⟩ := mem_comap.mp hJ
    obtain ⟨W,hW,hWC⟩ := mem_comap.mp hC
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨a,⟨hx,hy⟩,ha,hz⟩ := ((hv U hU ε hε).and_eventually
      ((show ∀ᶠ a in atBot, a ∈ I from hI).and (ht.eventually hn))).exists
    refine ⟨a,hIJ ⟨ha,hsub hx⟩,hWC (hball ?_)⟩
    change dist (raw ν V j (-Real.log a.val)) 0 < ε
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg hz]
  obtain ⟨a,ha⟩ := (L ⊓ comap B (𝓝 0)).exists_seq_tendsto
  obtain ⟨hl,hb⟩ := tendsto_inf.mp ha
  obtain ⟨ha',hq⟩ := tendsto_inf.mp hl
  have hb' : Tendsto (B ∘ a) atTop (𝓝 0) := tendsto_comap_iff.mp hb
  refine ⟨_,ht.comp ha',?_,hb'⟩
  simpa only [Function.comp_def, Speed.spacing_neg_log] using! tendsto_comap_iff.mp hq

theorem detects (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ), 0 < D ∧ Parameters α κ ∧ 1 < A ∧
      let V := trajectory ν k hk D α κ A
      ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
      ∀ μ : FieldLaw 2,
        ¬(Scales μ (-Observation.rate μ p) ∧ Conformal (Magnetic.kernel μ) (-Observation.rate μ p)) →
        ∃ U ∈ 𝓝 μ, ∃ ε > (0:ℝ), ∀ᶠ a : Spacing in atBot,
          law ν S (probeUnit ν S p) a ∈ U → ε ≤ raw ν V j (-Real.log a.val) := by
  obtain ⟨k,hk,D,α,κ,A,hD,ha,hA,hn,h⟩ := wall hν j
  refine ⟨k,hk,D,α,κ,A,hD,ha,hA,?_⟩
  intro V S p hS hp μ hμ
  by_contra! hbad
  obtain ⟨_,ht,hl,hz⟩ := visit hν hS hp hn (μ := μ) (fun U hU ε hε =>
    (hbad U hU ε hε).mono fun a ha => ⟨ha.1,ha.2⟩)
  exact hμ (h hS hp ht hl hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
