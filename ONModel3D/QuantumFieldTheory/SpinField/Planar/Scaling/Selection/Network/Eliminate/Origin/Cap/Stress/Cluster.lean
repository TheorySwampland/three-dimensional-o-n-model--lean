module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The word law on windows at an arbitrary cluster law. No scale
invariance is used. When the stream is at rest near the windows, its
strain paired with the tensor of a small width is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Equator.Rigid.Special.Axis.Divergence.Field (entry weak_entry)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ} {m : ℕ}
    {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {α κ A : ℝ}

/-- The word law for steady windows at a cluster law. -/
theorem cluster_tested (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hk : 1 ≤ (k:ℝ)) (hg : 4 ≤ (k:ℝ)) (hq : Parameters α κ) (hA : 1 < A) (hM : Moves hν W Y k α κ A)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (l : Fin m → Fin 2) {f : Fin m → RealTest} {v : Fin m → Point 2}
    {P : Potential} (hf : Steady f v P) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : Spacing, a.val = ε →
      |windowDefect Q l f v P fun x i j => entry Q W Y k hk (depth A ε) a x i j| ≤ B * ε^δ := by
  have hv : Vanishing fun i => mesh (n i) := Response.mesh_vanishing.comp hn
  have hz : ∃ C : ℝ, ∀ᶠ i in atTop, (probeUnit ν S p (mesh (n i))).val ≤
      C * (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (n i))).val := by
    obtain ⟨L,_,hL,_,hc⟩ := probe_comparable hν hS hp
    have ht := Ratio.tendsto_atBot_of_vanishing hv
    refine ⟨L⁻¹,?_⟩
    filter_upwards [ht.eventually hc,ht.eventually (probe_pos hν hS hp)] with i h₁ h₃
    rw [← div_eq_inv_mul,le_div_iff₀ hL]
    simp only [probeUnit,dite_eq_left h₃]
    rw [inv_mul_le_iff₀ h₃,mul_comm]
    exact h₁.1
  obtain ⟨δ,B,hδ,hB,h⟩ := tested hν hS hg hq hA hM hn
    (Selection.probe_limit_of_tendsto hν hS hp hv hl) hz l hf
  refine ⟨δ,B,hδ,hB,?_⟩
  filter_upwards [h,Response.Coarse.depth_large (zero_le_one.trans hA.le)] with ε h h₁ a ha
  refine h a _ ha ?_
  intro L _ col g v x hv' hgc q hq i j
  exact weak_entry col g hν hS hp hn hl hQ W Y k hk hg h₁ a hv' hgc hq i j

theorem derived_zero (l : Fin m → Fin 2) (f : Fin m → RealTest) (k : Fin m) (ω : Field 2) :
    product₀ l (derived f 0 k) ω = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have h : derived f 0 k k = 0 := by
    simp only [derived,Function.update_self,Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  rw [h]
  exact map_zero (component (N := 2) (l k) ω)

/-- Windows away from the stream do not feel it. -/
theorem resting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hk : 1 ≤ (k:ℝ)) (hg : 4 ≤ (k:ℝ)) (hq : Parameters α κ) (hA : 1 < A) (hM : Moves hν W Y k α κ A)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (l : Fin m → Fin 2) {f : Fin m → RealTest} {P : Potential}
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hs : ∀ r i j, Disjoint (tsupport ⇑(f r)) (tsupport ⇑(P i j))) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : Spacing, a.val = ε →
      |work P fun x i j => ∫ ω, entry Q W Y k hk (depth A ε) a x i j ω *
        ∏ r, ω (componentTest (l r) (f r)) ∂Q.toMeasure| ≤ B * ε^δ := by
  have hsteady : Steady f 0 P := by
    refine ⟨hf,hd,hP,fun r x hx => ?_⟩
    have h : ∀ᶠ y in 𝓝 x, ∀ i j, P i j =ᶠ[𝓝 y] fun _ => 0 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        ((notMem_tsupport_iff_eventuallyEq.mp fun h =>
          Set.disjoint_left.mp (hs r i j) hx h) : P i j =ᶠ[𝓝 x] 0).eventually_nhds
    filter_upwards [h] with y hy
    funext i
    change velocity P i y = 0
    rw [Selection.Observation.Estimate.Discrete.Common.Stokes.velocity_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hy i j).fderiv_eq,(hy j i).fderiv_eq]
    simp
  obtain ⟨δ,B,hδ,hB,h⟩ := cluster_tested hν hS hp hk hg hq hA hM hn hl hQ l hsteady
  refine ⟨δ,B,hδ,hB,h.mono fun ε h a ha => ?_⟩
  have h₁ := h a ha
  simp only [windowDefect,derived_zero,integral_zero,Finset.sum_const_zero,add_zero] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
