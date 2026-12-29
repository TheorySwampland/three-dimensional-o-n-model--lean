module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Dense
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The traces approximating a test can be taken at distinct increasing
times. A small shift separates the times without leaving the region. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Margin (clock)
open Margin.Sequence (timePull timePull_apply)
open Probe (Traces)
open Recovery.Plane (Realization space stationary planeSpace)
open Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move move_add)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

private theorem pull_add (s u : ℝ) (v : Lp ℂ 2 Q.toMeasure) :
    timePull hν hS ha hl (s+u) v = timePull hν hS ha hl s (timePull hν hS ha hl u v) := by
  apply Lp.ext
  filter_upwards [timePull_apply hν hS ha hl (s+u) v,timePull_apply hν hS ha hl s (timePull hν hS ha hl u v),
    (stationary hν hS ha hl (Pi.single 0 s)).quasiMeasurePreserving.ae_eq_comp
      (timePull_apply hν hS ha hl u v)] with w h₁ h₂ h₃
  rw [h₁,h₂]
  refine Eq.trans ?_ h₃.symm
  change v (move _ w) = v (move (Pi.single 0 u) (move (Pi.single 0 s) w))
  rw [move_add,← Pi.single_add,add_comm u s]

include r hn hu hv ht he in
private theorem pull_near (s : ℝ) (v : space Q) :
    Tendsto (fun u : ℝ => timePull hν hS ha hl (s+u) v.val) (𝓝[>] 0) (𝓝 (timePull hν hS ha hl s v.val)) := by
  have hc := Probe.physical_clock r hν hS ha hl hn hu hv ht he
  have h₀ : Tendsto (fun u : ℝ => clock r hν hS ha hl hn hu hv ht he ((u:ℂ)*Complex.I) v) (𝓝[>] 0) (𝓝 v) := by
    have h := (hc.strong v).comp (s := Set.Ici (0:ℝ)) (f := fun u : ℝ => (u:ℂ)*Complex.I) (by fun_prop)
      fun u hu => by simpa using hu
    have h' := (h 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono (0:ℝ) Set.Ioi_subset_Ici_self)
    simpa [hc.zero] using! h'
  have hp (u : ℝ) (hu' : 0 < u) : ⟪v.val,timePull hν hS ha hl u v.val⟫_ℂ =
      ⟪v,clock r hν hS ha hl hn hu hv ht he ((u:ℂ)*Complex.I) v⟫_ℂ := by
    rw [Margin.clock_heat r hν hS ha hl hn hu hv ht he hu']
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v _).symm
  have hd : Tendsto (fun u : ℝ => ‖timePull hν hS ha hl u v.val - v.val‖^2) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) h₀)
    have h₂ := ((Complex.continuous_re.tendsto _).comp h₁).const_mul 2
    have h₃ := h₂.const_sub (‖v‖^2+‖v‖^2)
    have hv' : ‖v‖^2+‖v‖^2 - 2*(⟪v,v⟫_ℂ).re = 0 := by
      rw [show (⟪v,v⟫_ℂ).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) v]
      ring
    rw [hv'] at h₃
    refine h₃.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu'
    rw [norm_sub_rev,@norm_sub_sq ℂ,LinearIsometry.norm_map,hp u hu']
    change _ = ‖v‖^2 - 2*(⟪v,_⟫_ℂ).re + ‖v‖^2
    simp only [Function.comp_apply]
    ring
  have hz : Tendsto (fun u : ℝ => timePull hν hS ha hl u v.val) (𝓝[>] 0) (𝓝 v.val) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp hd
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using this
  refine (((timePull hν hS ha hl s).continuous.tendsto _).comp hz).congr fun u => ?_
  exact (pull_add hν hS ha hl s u v.val).symm

private theorem apart {m : ℕ} (s : Fin m → ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Function.Injective fun j : Fin m => s j + d*((j:ℝ)+1) := by
  have h (i j : Fin m) (hij : i ≠ j) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, s i + d*((i:ℝ)+1) ≠ s j + d*((j:ℝ)+1) := by
    by_cases hs : s i = s j
    · filter_upwards [self_mem_nhdsWithin] with d hd he
      rw [hs,add_right_inj] at he
      have hc := mul_left_cancel₀ (ne_of_gt (show 0 < d from hd)) he
      exact hij (Fin.ext (by exact_mod_cast add_right_cancel hc))
    · have hc (i : Fin m) : Tendsto (fun d : ℝ => s i + d*((i:ℝ)+1)) (𝓝[>] 0) (𝓝 (s i)) := by
        have hh : Continuous fun d : ℝ => s i + d*((i:ℝ)+1) := by fun_prop
        simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      exact (((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr hs)).mono fun d hd => sub_ne_zero.mp hd
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_imp_distrib_left.mpr (h i j)]
    with d hd i j he
  by_contra hij
  exact hd i j hij he

include r hn hu hv ht he in
/-- Finitely many traces at strictly increasing times in the region. -/
theorem ordered (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {M : MomentFamily 2}
    {hm : RepresentsMoments Q M} (T : Traces hm) (k₀ : ℕ) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) {O : Set (Point 2)} (ho : IsOpen O) (hO : tsupport ⇑f ⊆ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (i : Fin m → Fin 2) (k : Fin m → ℕ) (x : Fin m → Point 2) (c : Fin m → ℝ),
      (∀ j, k₀ ≤ k j ∧ x j ∈ O) ∧ StrictMono (fun j => x j 0) ∧
      ‖reading hm f - ∑ j, c j • placed hν hS ha hl T (i j) (k j) (x j)‖ < ε := by
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (dense hν hS ha hl hp hQ T k₀ hf) (ε/2) (half_pos hε)
  obtain ⟨m,c,g,rfl⟩ := Submodule.mem_span_set'.mp hw
  have hg (j : Fin m) : ∃ (i : Fin 2) (k : ℕ) (x : Point 2), k₀ ≤ k ∧ x ∈ tsupport ⇑f ∧
      (g j).val = placed hν hS ha hl T i k x := (g j).property
  choose i k x hk hx hg using hg
  let y (d : ℝ) (j : Fin m) : Point 2 := x j + Pi.single 0 (d*((j:ℝ)+1))
  have hy₀ (d : ℝ) (j : Fin m) : y d j 0 = x j 0 + d*((j:ℝ)+1) := by simp [y]
  have hspot (d : ℝ) (j : Fin m) : spot (y d j) = spot (x j) := by
    have hh : (Reading.event (y d j)).2 = (Reading.event (x j)).2 := by
      ext l
      change (x j + Pi.single 0 (d*((j:ℝ)+1)) : Point 2) l.succ = x j l.succ
      simp
    rw [spot,hh,spot]
  have hz (j : Fin m) : Tendsto (fun d : ℝ => d*((j:ℝ)+1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous fun d : ℝ => d*((j:ℝ)+1) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact mul_pos hd (by positivity)
  have hlim : Tendsto (fun d : ℝ => ∑ j, c j • placed hν hS ha hl T (i j) (k j) (y d j)) (𝓝[>] 0)
      (𝓝 (∑ j, c j • (g j).val)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_smul ?_ (c j)
    rw [hg j]
    refine ((pull_near r hν hS ha hl hn hu hv ht he (x j 0) (T.vector (i j) (k j) (spot (x j)))).comp
      (hz j)).congr fun d => ?_
    rw [placed,hy₀,hspot]
    rfl
  have hin (j : Fin m) : ∀ᶠ d : ℝ in 𝓝[>] 0, y d j ∈ O := by
    have hh : Continuous fun d : ℝ => y d j :=
      continuous_const.add ((continuous_single (0 : Fin 3)).comp (continuous_id.mul continuous_const))
    have h₀ := (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    rw [show y 0 j = x j by simp [y]] at h₀
    exact h₀.eventually_mem (ho.mem_nhds (hO (hx j)))
  obtain ⟨d,h₁,h₂,h₃⟩ := ((apart fun j => x j 0).and ((eventually_all.mpr hin).and
    (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε)))).exists
  let s (j : Fin m) := y d j 0
  let e := Tuple.sort s
  have hs : Function.Injective s := by
    have he' : s = fun j : Fin m => x j 0 + d*((j:ℝ)+1) := funext fun j => hy₀ d j
    rw [he']
    exact h₁
  refine ⟨m,i ∘ e,k ∘ e,y d ∘ e,c ∘ e,fun j => ⟨hk _,h₂ _⟩,
    (Tuple.monotone_sort s).strictMono_of_injective (hs.comp e.injective),?_⟩
  have hsum : (∑ j, (c ∘ e) j • placed hν hS ha hl T ((i ∘ e) j) ((k ∘ e) j) ((y d ∘ e) j)) =
      ∑ j, c j • placed hν hS ha hl T (i j) (k j) (y d j) :=
    Equiv.sum_comp e fun j => c j • placed hν hS ha hl T (i j) (k j) (y d j)
  rw [hsum,← dist_eq_norm]
  refine (dist_triangle _ (∑ j, c j • (g j).val) _).trans_lt ?_
  rw [dist_comm (∑ j, c j • (g j).val)]
  linarith only [hd,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
