module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Charge

/-! # Conservation and the internal charge of the joint family

The stress tensor and the current are conserved in the presence of both
species. The charge of the current rotates every enclosed spin and
leaves the conserved fields fixed. All statements follow from the pure
families by replacing the other species with magnetic pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff
open MeasureTheory Set QFTInfra.Theory.Symmetry

variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ}

theorem vary_zero (hs : IsSplit Δ Bj Bt P Q G) (m : Fin n → Label) {y : Config 2 (n+1)}
    (hy : Injective y) :
    G (n+1) (Fin.cons (vary (spin 0)) m) y = -G (n+1) (Fin.cons (spin 1) m) y := by
  refine (spin_expands hs ![(Pi.single 0 1 : Current.SpinVector) 1,
    -(Pi.single 0 1 : Current.SpinVector) 0] n m y hy).trans ?_
  simp [Fin.sum_univ_two]

theorem vary_one (hs : IsSplit Δ Bj Bt P Q G) (m : Fin n → Label) {y : Config 2 (n+1)}
    (hy : Injective y) :
    G (n+1) (Fin.cons (vary (spin 1)) m) y = G (n+1) (Fin.cons (spin 0) m) y := by
  refine (spin_expands hs ![(Pi.single 1 1 : Current.SpinVector) 1,
    -(Pi.single 1 1 : Current.SpinVector) 0] n m y hy).trans ?_
  simp [Fin.sum_univ_two]

/-- Every symmetric pair of the stress tensor is a singlet. -/
theorem tensor_neutral (hs : IsSplit Δ Bj Bt P Q G) (B : ℝ) (A : Stress.Tensor) :
    (tensorRule Δ B A).Neutral G := by
  intro n l h x hx
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Fin.sum_univ_two]
  have key (w : ℝ) (y : Config 2 (n+2)) (hy : Injective y) :
      w * (G (n+2) (Fin.cons (vary (spin 0)) (Fin.cons (spin 0) l)) y +
          G (n+2) (Fin.cons (spin 0) (Fin.cons (vary (spin 0)) l)) y) +
        w * (G (n+2) (Fin.cons (vary (spin 1)) (Fin.cons (spin 1) l)) y +
          G (n+2) (Fin.cons (spin 1) (Fin.cons (vary (spin 1)) l)) y) = 0 := by
    have hz := hy.comp (Equiv.swap (0 : Fin (n+2)) 1).injective
    have hp (a b : Label) := hs.permutation (n+2) (Fin.cons a (Fin.cons b l)) y hy
      (Equiv.swap 0 1)
    simp only [cons_swap] at hp
    rw [← hp (spin 0) (vary (spin 0)), ← hp (spin 1) (vary (spin 1)), vary_zero hs _ hz,
      vary_one hs _ hz, hp, hp, vary_zero hs _ hy, vary_one hs _ hy]
    ring
  exact key _ _ (hx (d, 0))

theorem charge_base (hs : IsSplit Δ Bj Bt P Q G)
    (hP : HasInternalWardIdentity P (fun _ : Unit => Current.vector) (fun _ => Current.vary))
    (u : Fin n → Current.Label) : Charge G n (.inl ∘ u) := by
  intro x hx p r hr ha
  have hi : ∫ y in {y : Point 2 | radius y < r},
      density G Joint.current outward (.inl ∘ u) x p r y =
      ∫ y in {y : Point 2 | radius y < r}, density P Current.vector outward u x p r y := by
    refine density_integral_congr fun N hN k => ?_
    have ht := hs.currents (n+1) (Fin.cons (Current.vector k) u) _
      (sphere_injective hx hr ha hN)
    change G (n+1) (Sum.inl ∘ Fin.cons (Current.vector k) u) _ = _ at ht
    rwa [Fin.comp_cons] at ht
  rw [hi]
  refine ((hP () n u x hx p r hr ha).2).trans (Finset.sum_congr rfl fun i _ => ?_)
  have ht : turned G (.inl ∘ u) x i = P n (update u i (Current.vary (u i))) x := by
    rw [← hs.currents n _ x hx]
    change G n (update (Sum.inl ∘ u) i (.inl (Current.vary (u i)))) x =
      G n (Sum.inl ∘ update u i (Current.vary (u i))) x
    rw [comp_update]
  rw [ht]

theorem charge_all (hs : IsSplit Δ Bj Bt P Q G)
    (hP : HasInternalWardIdentity P (fun _ : Unit => Current.vector) (fun _ => Current.vary)) :
    ∀ n l, Charge G n l := by
  refine word_induction (fun s => s ∈ range Sum.inl) _ (fun n l hl => ?_)
    (fun n l π h => charge_permute hs l π h) fun n l s hb _ h₂ => ?_
  · choose u hu using hl
    rw [show l = Sum.inl ∘ u from funext fun i => (hu i).symm]
    exact charge_base hs hP u
  · rcases s with s | A
    · exact (hb ⟨s, rfl⟩).elim
    · refine charge_split hs (tensor_splits hs A) (tensor_neutral hs Bt _) (fun n l x hx => ?_) l
        fun i => h₂ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
      have h := hs.tensorLinear (n+1) (Fin.cons (.inr A) l) x hx 0
      simp only [Fin.update_cons_zero] at h
      exact (h.mk' _).map_zero

/-- The sphere flux of the current rotates each enclosed spin in the
presence of further currents and stress tensors. -/
theorem field_charge (hs : IsSplit Δ Bj Bt P Q G)
    (hP : HasInternalWardIdentity P (fun _ : Unit => Current.vector) (fun _ => Current.vary)) :
    HasInternalWardIdentity G (fun _ : Unit => Joint.current) (fun _ => vary) :=
  fun _ n l x hx p r hr ha =>
    ⟨density_integrable hs outward_continuous l hx hr ha, charge_all hs hP n l x hx p r hr ha⟩

/-- The conservation laws and the field charge in the joint target. -/
theorem conservation {K : Kernel 2} {Cj : ℝ} (hs : IsSplit Δ Bj Bt P Q G)
    (hP : Current.IsCurrentKernel K Δ Cj P) (hQ : Q.IsConformal (fun _ => Δ)) :
    ScalarCurrentKernel.IsConserved (CurrentStressKernel.currentSlots G) ∧
      ScalarStressKernel.IsConservedTraceless G ∧
        HasInternalWardIdentity G (fun _ : Unit => Joint.current) (fun _ => vary) :=
  ⟨slots_conserved hs hP.conformal.conserved, stress_conserved hs hQ.stress,
    field_charge hs hP.charge⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
