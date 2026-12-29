module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Pair
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Relative compactness of the orbit of each vector under the local stabilizer. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion mem_conjugate)
open Lower.Contact (openSquare openSquare_open)
open Edge (weak weak_inner)
open scoped Topology InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

private theorem orbit_limit (m : Magnetic Ω M j D) (h : Ambient Ω M)
    (V : Ultrafilter (stabilizer M j)) :
    ∃ L : H →L[ℂ] H, ∀ x : H, Tendsto (fun u : stabilizer M j => u.val x) V (𝓝 (L x)) := by
  let G := ↥(stabilizer M j)
  let u (i : G) : Motion H := i.val
  let ξ : G → H := fun _ => Ω
  have hc : Condition Ω M V ξ := by
    refine ⟨fun _ => h.norm, ?_⟩
    intro X _
    simpa only [ξ, sub_self] using tendsto_const_nhds (x := (0 : ℂ))
  let X (s : Test M) (i : G) := (u i).conjStarAlgEquiv s.op
  have hX (s : Test M) (i : G) : X s i ∈ M s.window := by
    rw [← (mem_stabilizer.mp i.property).2 s.window s.isOpen]
    apply mem_conjugate.mpr
    change (u i).conjStarAlgEquiv.symm ((u i).conjStarAlgEquiv s.op) ∈ M s.window
    rw [StarAlgEquiv.symm_apply_apply]
    exact s.inside h.generated
  have hnorm (s : Test M) (i : G) : ‖X s i‖ ≤ ‖s.op‖ :=
    (StarAlgEquiv.norm_map (u i).conjStarAlgEquiv s.op).le
  have hread (s : Test M) (i : G) : X s i Ω = u i (s.op Ω) := by
    have hfix : (u i).symm Ω = Ω := (u i).symm_apply_eq.mpr (m.fixed i.property).symm
    simp only [X, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hfix]
  have htracks (s : Test M) : Tracks V ξ u s.op (X s) := by
    unfold Tracks
    simpa only [ξ, hread, sub_self, norm_zero] using tendsto_const_nhds (x := (0 : ℝ))
  have hm : Models V ξ u M := fun s => ⟨X s, hX s, ⟨‖s.op‖, hnorm s⟩, htracks s⟩
  let Z (i : G) : H →L[ℂ] H := (u i).toLinearIsometry.toContinuousLinearMap
  have hZ (i : G) : ‖Z i‖ ≤ 1 := (u i).toLinearIsometry.norm_toContinuousLinearMap_le
  let L := weak V Z hZ
  have htest (s : Test M) : Tendsto (fun i : G => u i (s.op Ω)) V (𝓝 (L (s.op Ω))) := by
    have ht := (hm.strong hc h s (hX s) (hnorm s) (htracks s)).congr (hread s)
    have he : weak V (X s) (hnorm s) Ω = L (s.op Ω) := by
      apply ext_inner_left ℂ
      intro z
      have hi : Continuous (fun y : H => ⟪z, y⟫_ℂ) := continuous_const.inner continuous_id
      exact tendsto_nhds_unique ((hi.tendsto _).comp ht) (weak_inner V Z hZ z (s.op Ω))
    rwa [he] at ht
  refine ⟨L, fun x => ?_⟩
  have heq : Equicontinuous (fun i : G => (u i : H → H)) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun i => (u i).isometry.lipschitzWith)).equicontinuous
  have hclosed := heq.isClosed_setOfPred_tendsto (l := (V : Filter G)) L.continuous
  let F := openSquare 0 1
  have hdense := h.cyclic F (openSquare_open _ _) (square_nonempty _ one_pos)
  refine closure_minimal ?_ hclosed (hdense x)
  rintro _ ⟨B, rfl⟩
  exact htest ⟨0, 1, 2, one_pos, one_lt_two, B.val, B.property⟩

/-- Every vector has relatively compact orbit under the stabilizer of the magnetic image. -/
theorem Magnetic.orbit (m : Magnetic Ω M j D) (h : Ambient Ω M) (x : H) :
    IsCompact (closure (Set.range fun u : stabilizer M j => u.val x)) := by
  let f (u : stabilizer M j) := u.val x
  have ht : TotallyBounded (Set.range f) := by
    apply totallyBounded_iff_ultrafilter.mpr
    intro W hW
    have hw : f '' univ ∈ W := Ultrafilter.mem_coe.mp
      (by simpa only [image_univ] using le_principal_iff.mp hW)
    obtain ⟨L, hL⟩ := orbit_limit m h (Ultrafilter.ofComapInfPrincipal hw)
    have hmap := Ultrafilter.ofComapInfPrincipal_eq_of_map hw
    apply cauchy_nhds (a := L x) |>.mono
    rw [← hmap, Ultrafilter.coe_map]
    exact hL x
  exact ht.closure.isCompact_of_isClosed isClosed_closure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
