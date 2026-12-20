module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Action
public import NonzeroQFT.OSClusterProduct
public import NonzeroQFT.OSReality
public import NonzeroQFT.EuclideanTranslationTest

/-! Positive-time polynomials of a finite multiplet. The reflection
and the admissible region are parameters so coordinate and oblique
reflections can use the same construction before full rotation
invariance has been established. Labels are kept in their original
order in the Euclidean reflected tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply
  conjugateTest conjugateTest_apply)
open scoped ComplexConjugate

abbrev Region := (n : ℕ) → Set (Config 2 n)
abbrev Mirror := Point 2 ≃L[ℝ] Point 2

variable {N : ℕ+} {n m : ℕ}

def ReflectedRelation (R : Mirror) (f : Test 2 n) (g : Test 2 m) (h : Test 2 (n+m)) : Prop :=
  ∀ x, h x = conj (f (fun i => R (x (Fin.castAdd m i)))) * g (fun j => x (Fin.natAdd n j))

def PositiveForm (M : MomentFamily N) (R : Mirror) (P : Region) : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (l : (i : Fin k) → Fin (n i) → Fin N)
    (f : (i : Fin k) → Test 2 (n i)), (∀ i, tsupport ⇑(f i) ⊆ P (n i)) →
    ∀ h : (i j : Fin k) → Test 2 (n i + n j),
      (∀ i j, ReflectedRelation R (f i) (f j) (h i j)) →
      let q := ∑ i, ∑ j, M (n i + n j) (Fin.append (l i) (l j)) (h i j)
      q.im = 0 ∧ 0 ≤ q.re

structure HalfWord (N : ℕ+) (P : Region) where
  order : ℕ
  labels : Fin order → Fin N
  test : Test 2 order
  support : tsupport ⇑test ⊆ P order

def reflect (R : Mirror) (f : Test 2 n) : Test 2 n :=
  conjugateTest n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => R) f)

theorem reflect_apply (R : Mirror) (f : Test 2 n) (x : Config 2 n) :
    reflect R f x = conj (f (fun i => R (x i))) := by
  rw [reflect,conjugateTest_apply]
  rfl

def reflectedTensor (R : Mirror) (f : Test 2 n) (g : Test 2 m) : Test 2 (n+m) :=
  clusterTensor (reflect R f) g 0

theorem reflectedTensor_spec (R : Mirror) (f : Test 2 n) (g : Test 2 m) :
    ReflectedRelation R f g (reflectedTensor R f g) := by
  intro x
  simp only [reflectedTensor,clusterTensor_apply,reflect_apply,sub_zero]

theorem ReflectedRelation.scaled {R : Mirror} {f : Test 2 n} {g : Test 2 m}
    {h : Test 2 (n+m)} (ht : ReflectedRelation R f g h) (a b : ℂ) :
    ReflectedRelation R (a • f) (b • g) ((conj a * b) • h) := by
  intro x
  simp only [smul_apply,smul_eq_mul,map_mul,ht x]
  ring

variable {P : Region} {R : Mirror} {M : MomentFamily N}

def innerWord (M : MomentFamily N) (R : Mirror) (u v : HalfWord N P) : ℂ :=
  M (u.order + v.order) (Fin.append u.labels v.labels) (reflectedTensor R u.test v.test)

theorem PositiveForm.matrix (hp : PositiveForm M R P) (k : ℕ) (u : Fin k → HalfWord N P)
    (c : Fin k → ℂ) :
    let q := ∑ i, ∑ j, conj (c i) * c j * innerWord M R (u i) (u j)
    q.im = 0 ∧ 0 ≤ q.re := by
  have ht (i : Fin k) : tsupport ⇑(c i • (u i).test) ⊆ P (u i).order :=
    (tsupport_smul_subset_right (fun _ => c i) (u i).test).trans (u i).support
  have h := hp k (fun i => (u i).order) (fun i => (u i).labels)
    (fun i => c i • (u i).test) ht
    (fun i j => (conj (c i) * c j) • reflectedTensor R (u i).test (u j).test)
    (fun _ _ => (reflectedTensor_spec _ _ _).scaled _ _)
  simpa only [map_smul,smul_eq_mul,innerWord] using h

theorem PositiveForm.inner_conj (hp : PositiveForm M R P) (u v : HalfWord N P) :
    conj (innerWord M R v u) = innerWord M R u v := by
  have hd (w : HalfWord N P) : (innerWord M R w w).im = 0 := by
    simpa only [Fin.sum_univ_one,map_one,one_mul] using
      (hp.matrix 1 (fun _ => w) (fun _ => 1)).1
  have h1 := (hp.matrix 2 ![u,v] ![1,1]).1
  have h2 := (hp.matrix 2 ![u,v] ![1,Complex.I]).1
  simp [Fin.sum_univ_two,hd] at h1 h2
  apply Complex.ext <;> simp <;> linarith

theorem PositiveForm.gram_nonneg (hp : PositiveForm M R P) (f : HalfWord N P →₀ ℂ) :
    0 ≤ (Vacuum.gramForm (innerWord M R) f f).re := by
  classical
  let e := (Fintype.equivFin ↥f.support).symm
  let u (i : Fin (Fintype.card ↥f.support)) := (e i).val
  have he (g : HalfWord N P → ℂ) : ∑ i, g (u i) = ∑ w ∈ f.support, g w :=
    (Equiv.sum_comp e (fun z => g z.val)).trans (Finset.sum_coe_sort _ _)
  let B (v w : HalfWord N P) := conj (f v) * f w * innerWord M R v w
  have h := (hp.matrix _ u (f ∘ u)).2
  change 0 ≤ (∑ i, ∑ j, B (u i) (u j)).re at h
  simp_rw [he (B _)] at h
  rw [he (fun v => ∑ w ∈ f.support, B v w)] at h
  exact h

def PositiveForm.gram (hp : PositiveForm M R P) : Vacuum.Gram (HalfWord N P) :=
  ⟨innerWord M R,hp.inner_conj,hp.gram_nonneg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
