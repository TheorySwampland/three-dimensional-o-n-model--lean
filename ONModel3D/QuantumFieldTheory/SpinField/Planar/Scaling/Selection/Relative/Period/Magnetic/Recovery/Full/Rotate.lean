module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Defect

/-! The equivariant tangent projection preserves the exterior kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet)
open Slot (Mass point)
open Initial (Tested)
open Initial.Place (Valid)
open Mark.Orbit (push pull permute polarity)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Signed)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}

variable (g : Signed (Fin 2))

theorem permute_inverse (O : Family) : permute g (permute g⁻¹ O) = O := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Mark.Orbit.changeItem g (Mark.Orbit.changeItem g⁻¹ (O.2 i)) = O.2 i
  cases O.2 i with
  | inl x =>
    change Sum.inl (x.1,x.2.1,g.perm (g.perm.symm x.2.2)) = _
    rw [Equiv.apply_symm_apply]
  | inr x => rfl

theorem permuted {O : Family} (ho : Exterior F u O) : Exterior F u (permute g O) := by
  refine ⟨⟨fun i j hij => (Mark.Orbit.free g _ _ _ _).mpr (ho.valid.1 hij),fun i => ?_⟩,
    fun i => ?_⟩
  · have he (x : Item) : (Mark.Orbit.changeItem g x).first = x.first := by cases x <;> rfl
    change F.period ^ F.octave (Mark.Orbit.changeItem g (O.2 i)).first =
      (Mark.Orbit.changeItem g (O.2 i)).first
    rw [he]
    exact ho.valid.2 i
  have he (x : Item) : Outside F u (Mark.Orbit.changeItem g x) ↔ Outside F u x := by
    cases x <;> rfl
  exact (he _).mpr (ho.outside i)

variable (h : Chart η P R) (hs : Signs F R) (hA : 1 ≤ F.protect)

include h hs hA

theorem push_mem {V : Values n (Mass F u)} (hv : V ∈ kernel P) :
    (fun j => push g (V j)) ∈ kernel P := by
  rw [mem_kernel]
  intro O hO
  have ho := permuted g⁻¹ hO
  have he := turn g h hs (ho.join hA) V
  rwa [permute_inverse,mem_kernel.mp hv _ ho,smul_zero] at he

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Center (average projection)

variable {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    {V : Values n (A → Mass F u)}

theorem average_mem (hv : V ∈ letterKernel P) : average ρ V ∈ letterKernel P := by
  refine mem_letterKernel.mpr fun a => ?_
  have ht : (fun j => average ρ V j a) =
      (Fintype.card (Signed (Fin 2)) : ℝ)⁻¹ • ∑ s : Signed (Fin 2),
        (fun j => push s⁻¹ (V j (ρ (1,s) a))) := by
    funext j
    simp only [Center.average_apply,Initial.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,
      Initial.Orbit.action_apply]
  rw [ht]
  exact (kernel P).smul_mem _ ((kernel P).sum_mem fun s _ =>
    push_mem s⁻¹ h hs hA (mem_letterKernel.mp hv _))

theorem projection_mem (hv : V ∈ letterKernel P) : projection ρ V ∈ letterKernel P := by
  rw [Center.projection_def]
  have he := average_mem h hs hA ρ hv
  exact (letterKernel P).sub_mem he (Center.background_mem _ (Center.sum_mem _ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
