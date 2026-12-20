module

public import ONModel3D.StatisticalMechanics.CenterPlane.Turn
public import ONModel3D.StatisticalMechanics.CenterPlane.Vector
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! The single-site energy variation of center-plane/diamond.md, lines 70–79.
Every positive and negative coordinate neighbor contributes one linear probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open PhaseDiagram PhaseDiagram.Pressure
open scoped InnerProductSpace

variable {N : ℕ+}

def neighborProbe (N : ℕ+) (x : Site) : SpinSpace N →L[ℝ] C(SpinConfiguration N, ℝ) :=
  ∑ t : Fin 3, (siteProbe N (x + Pi.single t 1) + siteProbe N (x - Pi.single t 1))

theorem neighborProbe_apply (x : Site) (v : SpinSpace N) (σ : SpinConfiguration N) :
    neighborProbe N x v σ =
      ∑ t : Fin 3, (⟪v, (σ (x + Pi.single t 1)).val⟫_ℝ +
        ⟪v, (σ (x - Pi.single t 1)).val⟫_ℝ) := by
  rw [neighborProbe, ← ContinuousLinearMap.apply_apply, map_sum, ContinuousMap.sum_apply]
  simp only [ContinuousLinearMap.apply_apply, add_apply,
    ContinuousMap.add_apply, siteProbe_apply]

private theorem step_ne (x : Site) (t : Fin 3) : x + Pi.single t 1 ≠ x ∧ x - Pi.single t 1 ≠ x := by
  constructor <;> intro h <;> have he := congrFun h t <;> simp at he

theorem neighborProbe_turn (x : Site) (v : SpinSpace N) (u : Rot N) (σ : SpinConfiguration N) :
    neighborProbe N x v (turn {x} (fun _ => u) σ) = neighborProbe N x v σ := by
  rw [neighborProbe_apply, neighborProbe_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [turn, Finset.mem_singleton, ite_eq_right (step_ne x t).1,
    ite_eq_right (step_ne x t).2]

private theorem sum_incident (x : Site) (F : LatticeBond → ℝ) :
    (∑ e ∈ incidentBonds {x}, F e) =
      ∑ t : Fin 3, (F (x, t) + F (x - Pi.single t 1, t)) := by
  let f (t : Fin 3) : LatticeBond := (x, t)
  let g (t : Fin 3) : LatticeBond := (x - Pi.single t 1, t)
  have he : incidentBonds {x} = Finset.univ.image f ∪ Finset.univ.image g := by
    ext ⟨a, t⟩
    simp only [mem_incident, Finset.mem_singleton, target, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, f, g, Prod.mk.injEq]
    simp [eq_comm, eq_sub_iff_add_eq]
  have hd : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    apply Finset.disjoint_left.mpr
    intro e hf hg
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf
    exact (step_ne x t).2 (congrArg Prod.fst hj.symm)
  rw [he, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h),
    Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.sum_add_distrib]

theorem energy_singleton (x : Site) (σ : SpinConfiguration N) :
    energy N (incidentBonds {x}) σ = neighborProbe N x (σ x).val σ := by
  rw [energy_apply, sum_incident, neighborProbe_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [bondValue_apply, target, sub_add_cancel]
  rw [real_inner_comm (σ x).val (σ (x - Pi.single t 1)).val]

theorem changeWeight_singleton (β : ℝ) (x : Site) (u : Rot N) (σ : SpinConfiguration N) :
    changeWeight β {x} (fun _ => u) σ =
      NormedSpace.exp (β • neighborProbe N x ((rotateSpin u (σ x)).val - (σ x).val)) σ := by
  have hx : turn {x} (fun _ => u) σ x = rotateSpin u (σ x) := by simp [turn]
  rw [changeWeight_apply, energy_singleton, energy_singleton, hx, neighborProbe_turn,
    Laplace.exp_smul_apply, map_sub, ContinuousMap.sub_apply]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
