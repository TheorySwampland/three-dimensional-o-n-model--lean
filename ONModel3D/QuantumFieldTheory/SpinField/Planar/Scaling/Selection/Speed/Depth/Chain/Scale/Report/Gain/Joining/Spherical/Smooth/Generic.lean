module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Move
public import NonzeroQFT.RegularityOrder
public import NonzeroQFT.AngularGeneration

/-! A finite sequence of arbitrarily small plane rotations makes every coordinate of every prescribed nonzero difference nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open QFTInfra.Foundation Filter Finset
open ConstructiveQFT.Model.Ising3D.ScalingLimit (planeRotation planeRotation_zero
  planeRotation_orthogonal coordinatePlaneRotation_mulVec_left coordinatePlaneRotation_mulVec_right
  coordinatePlaneRotation_mulVec_other rotationPointEquiv DistinctAxisProjections)
open scoped Topology Classical

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

private theorem continuous_turn {i j : Fin 3} (hij : i ≠ j) (x : Point 2) (k : Fin 3) :
    Continuous (fun t => (planeRotation i j t).mulVec x k) := by
  by_cases hi : k = i
  · subst k
    simp only [planeRotation,coordinatePlaneRotation_mulVec_left hij]
    exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  by_cases hj : k = j
  · subst k
    simp only [planeRotation,coordinatePlaneRotation_mulVec_right hij]
    exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
  simp only [planeRotation,coordinatePlaneRotation_mulVec_other hi hj]
  exact continuous_const

private theorem avoid {ι : Type} [Fintype ι] (v : ι → Point 2) (hv : ∀ i, v i ≠ 0)
    (s : Finset (Fin 3 × ι)) :
    ∃ U : Mat, U.transpose * U = 1 ∧ ∀ p ∈ s, U.mulVec (v p.2) p.1 ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨U,hU,hu⟩ := ih
    let y := U.mulVec (v p.2)
    by_cases hp : y p.1 = 0
    · have hy : y ≠ 0 := fun h => hv p.2 ((rotationPointEquiv U hU).injective
        (h.trans (map_zero (rotationPointEquiv U hU)).symm))
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      have hij : p.1 ≠ j := fun h => hj (h ▸ hp)
      have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ s,
          (planeRotation p.1 j t).mulVec (U.mulVec (v a.2)) a.1 ≠ 0 := by
        refine eventually_all.mpr fun a => ?_
        by_cases ha : a ∈ s
        · have he : (planeRotation p.1 j 0).mulVec (U.mulVec (v a.2)) a.1 ≠ 0 := by
            rw [planeRotation_zero hij,Matrix.one_mulVec]
            exact hu a ha
          exact (((continuous_turn hij _ _).tendsto 0).eventually
            (isOpen_ne.mem_nhds he)).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (ha h).elim
      have htime : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < Real.pi :=
        (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
          (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos))
      obtain ⟨t,⟨ht,hπ⟩,hs⟩ := (htime.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨planeRotation p.1 j t * U,?_,fun a ha => ?_⟩
      · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
          (planeRotation p.1 j t).transpose,planeRotation_orthogonal hij,Matrix.one_mul,hU]
      rw [← Matrix.mulVec_mulVec]
      rcases mem_insert.mp ha with rfl | ha
      · change (planeRotation a.1 j t).mulVec y a.1 ≠ 0
        rw [planeRotation,coordinatePlaneRotation_mulVec_left hij,hp,mul_zero,zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi ht hπ).ne' hj)
      exact hs a ha
    exact ⟨U,hU,fun a ha => (mem_insert.mp ha).elim (fun h => h ▸ hp) (hu a)⟩

theorem generic {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) :
    ∃ U : Mat, U.transpose * U = 1 ∧ DistinctAxisProjections (U.mulVec ∘ x) := by
  let I := {p : Fin n × Fin n // p.1 ≠ p.2}
  obtain ⟨U,hU,hu⟩ := avoid (fun p : I => x p.val.1 - x p.val.2)
    (fun p => sub_ne_zero.mpr (hx.ne p.property)) univ
  refine ⟨U,hU,fun j a b he => by_contra fun h => ?_⟩
  have hh := hu (j,⟨(a,b),h⟩) (mem_univ _)
  change U.mulVec (x a - x b) j ≠ 0 at hh
  rw [Matrix.mulVec_sub,Pi.sub_apply,sub_ne_zero] at hh
  exact hh he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
