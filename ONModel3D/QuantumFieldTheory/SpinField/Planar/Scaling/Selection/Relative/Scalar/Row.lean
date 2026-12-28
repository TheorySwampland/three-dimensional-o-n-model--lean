module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite

/-! The seed, the Euler defect and the entries used by the marked
generator form a finite linear test on a scalar table. No derivative
of the highest coefficient of a chosen representative is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar

open Module Terminal Measured Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet RealJet realForm)

variable {ι α R : Type} [CommRing R] [Algebra ℝ R] {n : ℕ}

def E (n : ℕ) : Module.End ℂ (Jet ℂ n) where
  toFun := euler n
  map_add' u v := by
    obtain ⟨x,rfl⟩ := reduction_surjective n u
    obtain ⟨y,rfl⟩ := reduction_surjective n v
    rw [← map_add,euler_apply,map_add,map_add,euler_apply,euler_apply]
  map_smul' c u := by
    obtain ⟨x,rfl⟩ := reduction_surjective n u
    have hm (y : Series) : reduction n (c • y) = c • reduction n y := map_smul (readJet n) c y
    rw [RingHom.id_apply,← hm,euler_apply,map_smul,hm,euler_apply]

variable (ψ : R →ₐ[ℝ] RealJet n)

def entry (z : α) : (α → R × R) →ₗ[ℝ] Jet ℂ n :=
  let u := ((realForm n).val.comp ψ).toLinearMap
  (u.comp ((LinearMap.fst ℝ R R).comp (LinearMap.proj z))) +
    algebraMap ℂ (Jet ℂ n) Complex.I • (u.comp ((LinearMap.snd ℝ R R).comp (LinearMap.proj z)))

theorem entry_apply (z : α) (q : α → R × R) : entry ψ z q = readPair ψ (q z) := rfl

variable [Fintype ι] (T : Observation ι α) (x : Column ι n)

abbrev Output (ι : Type) (n : ℕ) := ℂ × Jet ℂ n × (ι → ι → Jet ℂ n)

def check (z : α) : (α → R × R) →ₗ[ℝ] Output ι n :=
  (((Jet.constant ℂ n).toLinearMap.restrictScalars ℝ).comp (entry ψ z)).prod
    ((((E n).restrictScalars ℝ).comp (entry ψ z) -
      ∑ i, euler n (x i) • entry ψ (T.shift z i)).prod
      (LinearMap.pi fun i => LinearMap.pi fun j => entry ψ (T.shift (T.row i) j)))

theorem check_apply (z : α) (q : α → R × R) :
    check ψ T x z q =
      (Jet.constant ℂ n (readPair ψ (q z)),
       euler n (readPair ψ (q z)) - ∑ i, readPair ψ (q (T.shift z i)) * euler n (x i),
       fun i j => readPair ψ (q (T.shift (T.row i) j))) := by
  have he : (∑ i, euler n (x i) • entry ψ (T.shift z i)) q =
      ∑ i, readPair ψ (q (T.shift z i)) * euler n (x i) := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (euler n (x i)) (readPair ψ (q (T.shift z i)))
  exact congrArg (fun a => (Jet.constant ℂ n (readPair ψ (q z)),euler n (readPair ψ (q z)) - a,
    fun i j => readPair ψ (q (T.shift (T.row i) j)))) he

theorem support (z : α) :
    ∃ S : Finset α, ∀ q : α → R × R, (∀ a ∈ S, q a = 0) → check ψ T x z q = 0 := by
  classical
  let S := (Finset.univ.image (T.shift z)) ∪
    (Finset.univ.image (fun p : ι × ι => T.shift (T.row p.1) p.2))
  refine ⟨insert z S,fun q hq => ?_⟩
  have h₀ := hq z (Finset.mem_insert_self _ _)
  have h₁ (i) : q (T.shift z i) = 0 :=
    hq _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have h₂ (i j) : q (T.shift (T.row i) j) = 0 :=
    hq _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ (i,j)))))
  simp only [check_apply,h₀,h₁,h₂,show readPair ψ (0 : R × R) = 0 from
    (entry_apply ψ z 0).symm.trans (map_zero _),map_zero,
    show euler n 0 = 0 from map_zero (E n),zero_mul,Finset.sum_const_zero,sub_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Scalar
end
