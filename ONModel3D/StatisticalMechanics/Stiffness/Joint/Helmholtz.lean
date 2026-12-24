module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.HelmholtzShift
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Harmonic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Every compactly supported vector test is a limit in square norm of sums of a
curl and a gradient with compact support. A square integrable vector field that is
orthogonal to all of these has harmonic averages which vanish at infinity, so it is
zero by the mean value property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative eq_zero_of_harmonic_slot)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

/-- The double curl is the gradient of the divergence minus the Laplacian. -/
theorem curl_curl (h : Fin 3 → RealTest) (i : Fin 3) :
    curl (curl h) i = grad (div h) i + negativeLaplace (h i) := by
  have hn (f : RealTest) : negativeLaplace f = -(axisDerivative 0 (axisDerivative 0 f) +
      axisDerivative 1 (axisDerivative 1 f) + axisDerivative 2 (axisDerivative 2 f)) := by
    rw [negativeLaplace, Fin.sum_univ_three]
    rfl
  have h1 := axisDerivative_comm 1 0
  have h2 := axisDerivative_comm 2 0
  have h3 := axisDerivative_comm 2 1
  fin_cases i <;>
    simp only [curl, grad, div, hn, Fin.sum_univ_three, map_sub, map_add, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add,
      show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
      show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl, h1, h2, h3] <;>
    abel

/-- Square integrable vector fields. -/
abbrev Flow : Type := PiLp 2 fun _ : Fin 3 => Square

/-- The square integrable vector field of a smooth vector test. -/
def embed : (Fin 3 → RealTest) →ₗ[ℝ] Flow :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → Square)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => square.toLinearMap ∘ₗ LinearMap.proj i

theorem embed_apply (u : Fin 3 → RealTest) (i : Fin 3) : embed u i = square (u i) := rfl

theorem inner_embed (u v : Fin 3 → RealTest) : ⟪embed u, embed v⟫_ℝ = dot u v := by
  rw [PiLp.inner_apply, dot]
  exact Finset.sum_congr rfl fun i _ => inner_square_square _ _

/-- Sums of a curl and a gradient of compactly supported tests. -/
def potentials : Submodule ℝ ((Fin 3 → RealTest) × RealTest) where
  carrier := {p | Compact p.1 ∧ HasCompactSupport (⇑p.2)}
  zero_mem' := ⟨fun _ => HasCompactSupport.zero, HasCompactSupport.zero⟩
  add_mem' h k := ⟨fun i => (h.1 i).add (k.1 i), h.2.add k.2⟩
  smul_mem' _ _ h := ⟨fun i => (h.1 i).smul_left, h.2.smul_left⟩

/-- The square integrable fields of these sums. -/
def splitFields : Submodule ℝ Flow :=
  potentials.map (embed ∘ₗ LinearMap.coprod curlLinear gradLinear)

theorem mem_splitFields {h : Fin 3 → RealTest} {g : RealTest} (hh : Compact h)
    (hg : HasCompactSupport (⇑g)) : embed (curl h + grad g) ∈ splitFields :=
  Submodule.mem_map.mpr ⟨(h,g), ⟨hh,hg⟩, rfl⟩

/-- The component of a field orthogonal to curls and gradients annihilates tests. -/
theorem inner_component_zero {v : Flow} (hv : v ∈ splitFieldsᗮ) (i : Fin 3) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) : ⟪v i, square f⟫_ℝ = 0 := by
  let L : RealTest →ₗ[ℝ] ℝ := (innerSL ℝ (v i)).toLinearMap ∘ₗ square.toLinearMap
  have hL : Continuous L := (innerSL ℝ (v i)).continuous.comp square.continuous
  have hs (g : RealTest) : ⟪v, embed (Pi.single i g)⟫_ℝ = L g := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [embed_apply, Pi.single_eq_same]
      rfl
    · intro j _ hj
      rw [embed_apply, Pi.single_eq_of_ne hj, map_zero, inner_zero_right]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine eq_zero_of_harmonic_slot (n := 1)
    (F := MultilinearMap.ofSubsingleton (RingHom.id ℝ) RealTest ℝ (0 : Fin 1) L)
    (hL.comp (continuous_apply 0)) 0 (fun _ => f) (fun _ => hf) (fun g hg => ?_) ?_
  · have hc : Compact (Pi.single i g : Fin 3 → RealTest) := fun j => by
      by_cases hj : j = i
      · subst hj
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj]
        exact HasCompactSupport.zero
    have he : (Pi.single i (negativeLaplace g) : Fin 3 → RealTest) =
        curl (curl (Pi.single i g)) + grad (-div (Pi.single i g)) := by
      funext j
      have hn : grad (-div (Pi.single i g)) j = -grad (div (Pi.single i g)) j :=
        map_neg (axisDerivative j) _
      rw [Pi.add_apply, curl_curl, hn, add_neg_cancel_comm]
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, ← Wick.negativeLaplaceCLM_apply, map_zero]
    have hm := mem_splitFields (compact_curl hc) (g := -div (Pi.single i g)) (compact_div hc).neg
    have h0 := (Submodule.mem_orthogonal' _ _).mp hv _ hm
    rw [← he, hs] at h0
    simpa using h0
  · simpa [L] using tendsto_inner_shift (v i) hf

/-- Curls and gradients with compact support approximate every compact test. -/
theorem exists_curl_add_grad (u : Fin 3 → RealTest) (hu : Compact u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Fin 3 → RealTest) (g : RealTest), Compact h ∧ HasCompactSupport (⇑g) ∧
      dot (u - curl h - grad g) (u - curl h - grad g) < ε := by
  have hm : embed u ∈ splitFields.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => inner_component_zero hv i (hu i)
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hm (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨⟨h,g⟩, ⟨hh,hg⟩, rfl⟩ := Submodule.mem_map.mp hz
  refine ⟨h, g, hh, hg, ?_⟩
  have he : embed u - (embed ∘ₗ LinearMap.coprod curlLinear gradLinear) (h,g) =
      embed (u - curl h - grad g) := by
    rw [sub_sub, map_sub]
    rfl
  rw [dist_eq_norm, he] at hd
  rw [← inner_embed, real_inner_self_eq_norm_sq]
  exact (Real.lt_sqrt (norm_nonneg _)).mp hd

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
