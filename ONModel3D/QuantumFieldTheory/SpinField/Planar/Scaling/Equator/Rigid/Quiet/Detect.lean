module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable

/-! Every visit near a moving law forces a positive reading of a
fixed spatial component at a comparable integer radius. The test
uses one actual table for all probes and all visiting sequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian
open Trace (sample mesh)
open Stress.Fixed (prediction)
open Selection.Observation (rate)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open scoped Topology

private theorem exp_stamp (j : ℕ) : Real.exp (stamp j) = (↑(j+1:ℕ):ℝ) := by
  rw [stamp,Real.exp_neg,Real.exp_log (mesh j).property]
  simp only [mesh,reciprocal,inv_inv]

private theorem comparable {i j B : ℕ} {R : ℝ}
    (hB : Real.exp (1+R) ≤ B) (h : stamp i - stamp j ≤ 1+R) :
    i+1 ≤ B * (j+1) := by
  have he := (Real.exp_le_exp.mpr h).trans hB
  rw [Real.exp_sub,exp_stamp,exp_stamp,div_le_iff₀ (by positivity)] at he
  exact_mod_cast he

theorem detects (ν : State) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ),
      let V := trajectory ν k hk D α κ A
      ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
      ∀ Q ∈ clusterLaws ν S p, ¬ Scales Q (-rate Q p) →
        ∃ ε > (0:ℝ), ∃ B : ℕ, 0 < B ∧ ∃ U ∈ 𝓝 Q, ∀ᶠ n in atTop, sample ν S p n ∈ U →
          ∃ j : ℕ, n+1 ≤ B*(j+1) ∧ j+1 ≤ B*(n+1) ∧
            ε < prediction (component V j) (j+1) := by
  obtain ⟨k,hk,D,α,κ,A,T,_,hj,hw⟩ :=
    Trace.Source.Local.Report.External.Shell.detects_motion hν
  refine ⟨k,hk,D,α,κ,A,?_⟩
  intro V S p hS hp Q hQ hn
  obtain ⟨ε,he,R,_,hh⟩ := hw hS hp Q hQ hn
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (1+R))
  refine ⟨ε/16,by positivity,B,Nat.cast_pos.mp ((Real.exp_pos _).trans hB),?_⟩
  let L := atTop ⊓ comap (sample ν S p) (𝓝 Q)
  have : L.IsCountablyGenerated :=
    Selection.probe_visit_countablyGenerated hν hS hp Trace.vanishing Q
  have hl : ∀ᶠ n in L, ∃ j : ℕ, n+1 ≤ B*(j+1) ∧ j+1 ≤ B*(n+1) ∧
      ε/16 < prediction (component V j) (j+1) := by
    refine eventually_iff_seq_eventually.mpr fun u hu => ?_
    obtain ⟨hut,hup⟩ := tendsto_inf.mp hu
    have ht := stamp_limit.comp hut
    have hq : Tendsto (law ν S (probeUnit ν S p) ∘ Selection.Speed.spacing ∘ stamp ∘ u)
        atTop (𝓝 Q) := by
      have hg : Tendsto (sample ν S p ∘ u) atTop (𝓝 Q) := tendsto_comap_iff.mp hup
      simpa only [Function.comp_def,stamp,Selection.Speed.spacing_neg_log,sample] using! hg
    filter_upwards [hh _ ht hq,ht.eventually_ge_atTop R] with i hi hlate
    obtain ⟨s,h₁,h₂⟩ := hi
    obtain ⟨j,h₃,h₄⟩ := integer_wall ν hk D α κ A
      (show 0 ≤ s by linarith only [(abs_lt.mp h₁).1,hlate])
    have hd := (abs_sub_le (stamp j) s (stamp (u i))).trans (add_le_add h₃ h₁.le)
    obtain ⟨d,hd'⟩ := hj s
    rw [hd'] at h₂
    exact ⟨j, comparable hB.le ((le_abs_self _).trans (by rwa [abs_sub_comm])),
      comparable hB.le ((le_abs_self _).trans hd),
      (div_lt_iff₀' (by norm_num : (0:ℝ) < 16)).mpr (h₂.trans_le (h₄ d))⟩
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_inf_iff_superset.mp hl
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hJ
  exact ⟨U,hU,mem_of_superset hI fun _ hi hx => hIJ ⟨hi,hsub hx⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
