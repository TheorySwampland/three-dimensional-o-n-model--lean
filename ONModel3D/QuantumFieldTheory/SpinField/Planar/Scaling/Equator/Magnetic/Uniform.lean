module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Local uniform convergence of the original lattice observations in
the probe unit. A compact set of time offsets can be included in the
same assertion as a compact set of separated positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {n : ℕ} {t : ℕ → ℝ}

theorem locally_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (l : Fin n → Fin 2) :
    TendstoLocallyUniformlyOn (fun k => sample ν S p l (a k)) (kernel μ n l) atTop
      {y | Function.Injective y} := by
  obtain ⟨_, _, _, hk, _⟩ := reconstructs hν hS hp (μ := μ) ⟨a, ha, hl⟩
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun y hy => ?_
  apply tendsto_of_seq_tendsto
  intro u hu
  have h₁ := Tendsto.comp ((hk n l).1.continuousOn y hy) hu.snd
  have h₂ := sample_limit hν hS hp (ha.comp hu.fst) (hl.comp hu.fst) l hy
    (hu.snd.mono_right nhdsWithin_le_nhds)
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (l : Fin n → Fin 2) {B : Set (Config 2 n)} (hB : IsCompact B)
    (hi : ∀ y ∈ B, Function.Injective y) :
    TendstoUniformlyOn (fun k => sample ν S p l (a k)) (kernel μ n l) atTop B :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).mp
    ((locally_uniform hν hS hp ha hl l).mono fun _ hy => hi _ hy)

theorem continuousOn_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (l : Fin n → Fin 2) :
    ContinuousOn (fun q : ℝ × Config 2 n => kernel (Orbit.timeAct p q.1 μ) n l q.2)
      (Set.univ ×ˢ {x | Function.Injective x}) := by
  have hc : Continuous (fun q : ℝ × Config 2 n => (Orbit.timeAct p q.1 μ, q.2)) :=
    ((Orbit.continuous_timeAct hν hS hp hμ).comp continuous_fst).prodMk continuous_snd
  exact (continuousOn_joint hν hS hp l).comp hc.continuousOn fun q hq =>
    ⟨Orbit.timeAct_mem hν hS hp hμ q.1, hq.2⟩

/-- Uniformity in the observation time and in every insertion position. -/
theorem uniform_time (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (spacing (t k))) atTop (𝓝 μ))
    (l : Fin n → Fin 2) {B : Set (ℝ × Config 2 n)} (hB : IsCompact B)
    (hi : ∀ q ∈ B, Function.Injective q.2) :
    TendstoUniformlyOn (fun k q => sample ν S p l (spacing (t k + q.1)) q.2)
      (fun q => kernel (Orbit.timeAct p q.1 μ) n l q.2) atTop B := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hc := (continuousOn_orbit hν hS hp (μ := μ) ⟨spacing ∘ t, ha, hl⟩ l).mono
    (show B ⊆ Set.univ ×ˢ {x | Function.Injective x} from fun _ h => ⟨trivial, hi _ h⟩)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).mp
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun q hq => ?_
  apply tendsto_of_seq_tendsto
  intro u hu
  have hs := hu.snd.mono_right nhdsWithin_le_nhds
  have htime : Tendsto (fun j => t (u j).1 + (u j).2.1) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (q.1 - 1) (ht.comp hu.fst))
    filter_upwards [hs.fst_nhds.eventually_const_le (sub_one_lt q.1)] with j hj
    exact add_le_add_right hj _
  have hb : Vanishing (fun j => spacing (t (u j).1 + (u j).2.1)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hm := Orbit.tendsto_timeAct hν hS hp (ht.comp hu.fst) (hl.comp hu.fst) hs.fst_nhds
  have h₁ := Tendsto.comp (hc q hq) hu.snd
  have h₂ := sample_limit hν hS hp hb hm l (hi q hq) hs.snd_nhds
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
