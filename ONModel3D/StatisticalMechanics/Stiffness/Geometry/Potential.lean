module

public import ONModel3D.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! A curl-free field on the bonds of the cubic lattice is a difference field.
The potential is summed along the three axes in turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

variable {M : Type*} [AddCommGroup M]

/-- The sum of a sequence from zero to an integer. -/
def ramp (h : ℤ → M) (n : ℤ) : M := ∑ k ∈ Finset.Ico 0 n, h k - ∑ k ∈ Finset.Ico n 0, h k

theorem ramp_step (h : ℤ → M) (n : ℤ) : ramp h (n+1) = ramp h n + h n := by
  unfold ramp
  rcases le_or_gt 0 n with hn | hn
  · have h₁ : Finset.Ico 0 (n+1) = insert n (Finset.Ico 0 n) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h₁, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (a := n+1) (by omega),
      Finset.Ico_eq_empty_of_le hn]
    simp [add_comm]
  · have h₁ : Finset.Ico n 0 = insert n (Finset.Ico (n+1) 0) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h₁, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (a := 0) (b := n+1) (by omega),
      Finset.Ico_eq_empty_of_le (a := 0) hn.le]
    simp only [Finset.sum_empty]
    abel

/-- The sum of a field along one axis, starting from the coordinate plane. -/
def primitive (i : Fin 3) (h : Site → M) (x : Site) : M :=
  ramp (fun k => h (Function.update x i k)) (x i)

theorem primitive_step (i : Fin 3) (h : Site → M) (x : Site) :
    primitive i h (x + Pi.single i 1) = primitive i h x + h x := by
  have hu (k : ℤ) : Function.update (x + Pi.single i 1) i k = Function.update x i k := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  simp only [primitive, hu, Pi.add_apply, Pi.single_eq_same, ramp_step, Function.update_eq_self]

theorem primitive_other {i j : Fin 3} (hij : j ≠ i) (h : Site → M)
    (hj : ∀ x, h (x + Pi.single j 1) = h x) (x : Site) :
    primitive i h (x + Pi.single j 1) = primitive i h x := by
  have hu (k : ℤ) : Function.update (x + Pi.single j 1) i k =
      Function.update x i k + Pi.single j 1 := by
    ext l
    by_cases hl : l = i
    · subst l; simp [hij.symm]
    · simp [hl]
  simp only [primitive, hu, hj, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]

/-- The two ways around every unit square give the same sum. -/
def CurlFree (ω : Site → Fin 3 → M) : Prop := ∀ x i j,
  ω x i + ω (x + Pi.single i 1) j = ω x j + ω (x + Pi.single j 1) i

private theorem reduce {ω : Site → Fin 3 → M} (hω : CurlFree ω) (s : Finset (Fin 3))
    (hs : ∀ i ∈ s, ∀ x, ω x i = 0) (j : Fin 3) (hj : j ∉ s) :
    ∃ g : Site → M, CurlFree (fun x i => ω x i - (g (x + Pi.single i 1) - g x)) ∧
      ∀ i ∈ insert j s, ∀ x, ω x i - (g (x + Pi.single i 1) - g x) = 0 := by
  refine ⟨primitive j fun x => ω x j, fun x i k => ?_, fun i hi x => ?_⟩
  · have h := hω x i k
    have hc : x + Pi.single i 1 + Pi.single k 1 = x + Pi.single k 1 + Pi.single i (1:ℤ) := by
      abel
    simp only [hc]
    generalize primitive j (fun x => ω x j) = g
    calc _ = (ω x i + ω (x + Pi.single i 1) k) -
          (g (x + Pi.single k 1 + Pi.single i 1) - g x) := by abel
      _ = _ := by rw [h]; abel
  · rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [primitive_step]; abel
    · have hij : i ≠ j := by
        rintro rfl
        exact hj hi'
      have hc (y : Site) : ω (y + Pi.single i 1) j = ω y j := by
        have h := hω y i j
        rwa [hs i hi', hs i hi', zero_add, add_zero] at h
      rw [primitive_other hij _ hc, hs i hi']
      abel

theorem exists_potential {ω : Site → Fin 3 → M} (hω : CurlFree ω) :
    ∃ g : Site → M, ∀ x i, g (x + Pi.single i 1) = g x + ω x i := by
  obtain ⟨g₀, h₀, z₀⟩ := reduce hω ∅ (by simp) 0 (by simp)
  obtain ⟨g₁, h₁, z₁⟩ := reduce h₀ _ z₀ 1 (by decide)
  obtain ⟨g₂, _, z₂⟩ := reduce h₁ _ z₁ 2 (by decide)
  refine ⟨fun x => g₀ x + g₁ x + g₂ x, fun x i => ?_⟩
  have key (a b c a' b' c' w : M) (h : w - (a'-a) - (b'-b) - (c'-c) = 0) :
      a' + b' + c' = a + b + c + w := by
    rw [sub_sub, sub_sub, sub_eq_zero] at h
    rw [h]
    abel
  exact key _ _ _ _ _ _ _ (z₂ i (by fin_cases i <;> decide) x)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
