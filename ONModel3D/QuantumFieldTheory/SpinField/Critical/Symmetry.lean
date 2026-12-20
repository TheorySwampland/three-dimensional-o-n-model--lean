module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Distribution
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import NonzeroQFT.OSPositivity

/-! Permutation of arguments together with their component labels, and
reality under simultaneous reflection of the time coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint latticeTimeReflection)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

theorem jointWeight_permute (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (l : Fin n → Fin N) (π : Equiv.Perm (Fin n)) (z : Fin n → Site) :
    jointWeight ν b (l ∘ π) (z ∘ π) = jointWeight ν b l z := by
  unfold jointWeight spinMoment
  congr 1
  apply integral_congr_ae
  filter_upwards with σ
  exact Equiv.prod_comp π fun i => (σ (z i)).val (l i)

theorem jointSum_permute (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (S : Finset Site) (l : Fin n → Fin N) (π : Equiv.Perm (Fin n)) (f g : Test 2 n)
    (he : ∀ x, g x = f (x ∘ π)) : jointSum ν b S l g = jointSum ν b S (l ∘ π) f := by
  let P : Equiv.Perm (Fin n → ↥S) :=
    ⟨fun z => z ∘ π, fun z => z ∘ π.symm, fun z => by ext; simp, fun z => by ext; simp⟩
  rw [jointSum_apply, jointSum_apply]
  apply Fintype.sum_equiv P
  intro z
  rw [he, ← jointWeight_permute ν b l π]
  rfl

theorem JointConvergence.symmetric (h : JointConvergence ν a M L)
    (n : ℕ) (l : Fin n → Fin N) (π : Equiv.Perm (Fin n)) (f g : Test 2 n)
    (he : ∀ x, g x = f (x ∘ π)) : M n l g = M n (l ∘ π) f := by
  have := h.neBot
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto _ _ _) (h.tendsto _ _ _)
    (Eventually.of_forall fun _ => jointSum_permute ν _ _ l π f g he)

theorem reflect_site_twice (x : Site) : latticeTimeReflection (latticeTimeReflection x) = x :=
  latticeTimeReflection.left_inv x

theorem reflect_site_mem_box {r : ℕ} {x : Site} (hx : x ∈ box r) :
    latticeTimeReflection x ∈ box r := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  rw [Finset.mem_Icc]
  change -(r : ℤ) ≤ (if i = 0 then -x i else x i) ∧ (if i = 0 then -x i else x i) ≤ r
  split <;> omega

def reflectBox (r : ℕ) : Equiv.Perm ↥(box r) where
  toFun x := ⟨latticeTimeReflection x.val, reflect_site_mem_box x.property⟩
  invFun x := ⟨latticeTimeReflection x.val, reflect_site_mem_box x.property⟩
  left_inv x := Subtype.ext (reflect_site_twice x.val)
  right_inv x := Subtype.ext (reflect_site_twice x.val)

theorem reflect_sample (b : Spacing) (x : Site) :
    latticePoint b.val (latticeTimeReflection x) = timeReflection 2 (latticePoint b.val x) := by
  funext i
  by_cases hi : i = 0 <;> simp [latticePoint, latticeTimeReflection, timeReflection, hi]

theorem HasCubicSymmetry.reflect (hc : HasCubicSymmetry ν) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ latticeTimeReflection)
      ν.toMeasure ν.toMeasure := by
  let ε (i : Fin 3) : ℤ := if i = 0 then -1 else 1
  have hε (i) : ε i = 1 ∨ ε i = -1 := by unfold ε; split <;> simp
  have he : signedPermutation (Equiv.refl _) ε = ⇑latticeTimeReflection := by
    funext x i
    by_cases h : i = 0 <;> simp [ε, signedPermutation, latticeTimeReflection, h]
  have h := hc (Equiv.refl _) ε hε
  rw [he] at h
  exact h

theorem HasCubicSymmetry.jointWeight_reflect (hc : HasCubicSymmetry ν)
    (b : Spacing) (l : Fin n → Fin N) (z : Fin n → Site) :
    jointWeight ν b l (latticeTimeReflection ∘ z) = jointWeight ν b l z := by
  have h := integral_map hc.reflect.aemeasurable (continuous_spinProduct l z).aestronglyMeasurable
  rw [hc.reflect.map_eq] at h
  exact congrArg (fun y => (amplitude ν (meshRadius b))^n * y) h.symm

theorem HasCubicSymmetry.jointSum_reality (hc : HasCubicSymmetry ν)
    (b : Spacing) (r : ℕ) (l : Fin n → Fin N) (f g : Test 2 n)
    (he : ∀ x, g x = starRingEnd ℂ (f (timeReflectionN 2 x))) :
    jointSum ν b (box r) l g = starRingEnd ℂ (jointSum ν b (box r) l f) := by
  let e : Equiv.Perm (Fin n → ↥(box r)) := Equiv.piCongrRight fun _ => reflectBox r
  rw [jointSum_apply, jointSum_apply, map_sum]
  apply Fintype.sum_equiv e
  intro z
  let u : Fin n → Site := fun i => (z i).val
  have hpt : jointPoint b (latticeTimeReflection ∘ u) = timeReflectionN 2 (jointPoint b u) :=
    funext fun _ => reflect_sample _ _
  change (jointWeight ν b l u : ℂ) * g (jointPoint b u) =
    starRingEnd ℂ ((jointWeight ν b l (latticeTimeReflection ∘ u) : ℂ) *
      f (jointPoint b (latticeTimeReflection ∘ u)))
  rw [he, hc.jointWeight_reflect, hpt, map_mul, Complex.conj_ofReal]

theorem JointConvergence.reality (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν)
    (n : ℕ) (l : Fin n → Fin N) (f g : Test 2 n)
    (he : ∀ x, g x = starRingEnd ℂ (f (timeReflectionN 2 x))) :
    M n l g = starRingEnd ℂ (M n l f) := by
  have := h.neBot
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto _ _ _)
    (Complex.continuous_conj.continuousAt.tendsto.comp (h.tendsto n l f))
    (Eventually.of_forall fun _ => hc.jointSum_reality _ _ l f g he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
