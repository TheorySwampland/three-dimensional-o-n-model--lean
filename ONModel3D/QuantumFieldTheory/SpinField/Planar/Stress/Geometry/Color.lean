module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.TwoPoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Polarized
public import StressTensor.ThreePoint.Main

/-! Forget the colors after prescribing their ordered list. The mixed
kernel is multilinear in all stress slots on distinct configurations.
The value zero on collisions only supplies a total multilinear map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry.Color

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
  (MixedKernel IsSeparated IsSymmetricTraceless IsConserved transform inversionMatrix)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {k m : ℕ}

/-- A finite color word is read from the beginning of a single list of
labels, in the same order before and after each conformal transformation. -/
def labels (l : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor) : Fin (k + m) → Fin 2 ⊕ Tensor :=
  Fin.append (Sum.inr ∘ A) (fun i : Fin m => .inl (l i.val))

theorem labels_update (l : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor)
    (i : Fin k) (D : Tensor) :
    labels l m (Function.update A i D) = Function.update (labels l m A) (Fin.castAdd m i) (.inr D) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    by_cases he : j = i
    · subst j
      simp [labels]
    · simp only [labels, Fin.append_left, Function.comp_apply, Function.update_of_ne he,
        Function.update_of_ne (Fin.castAdd_inj.not.mpr he)]
  | right j =>
    have h : Fin.natAdd k j ≠ Fin.castAdd m i := by
      intro he
      have hc := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hc
      omega
    simp only [labels, Function.update_of_ne h, Fin.append_right]

theorem slot (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Config 2 k} {y : Config 2 m} (h : IsSeparated x y) (A : Fin k → Tensor) (i : Fin k) :
    let L := fun D => G (k + m) (labels l m (Function.update A i D)) (Fin.append x y)
    IsLinearMap ℝ L ∧ (∀ D, L D.transpose = L D) ∧ L 1 = 0 := by
  obtain ⟨hL, hs, ht⟩ := hg (k + m) (labels l m A) (Fin.append x y) h (Fin.castAdd m i)
  simp only [Function.update_eq_self] at hL hs ht
  simp only [labels_update]
  exact ⟨hL, hs, ht⟩

/-- Conversion to the uncolored mixed-kernel interface used by the
three-point classification. -/
def kernel (hg : IsPolarized G) (l : ℕ → Fin 2) : MixedKernel := by
  classical
  intro k m x y
  exact if h : IsSeparated x y then
    { toFun := fun A => G (k + m) (labels l m A) (Fin.append x y)
      map_update_add' := by
        intro dec A i P Q
        rw [Subsingleton.elim dec (instDecidableEqFin k)]
        exact (slot hg l h A i).1.map_add P Q
      map_update_smul' := by
        intro dec A i t P
        rw [Subsingleton.elim dec (instDecidableEqFin k)]
        exact (slot hg l h A i).1.map_smul t P }
  else 0

theorem kernel_apply (hg : IsPolarized G) (l : ℕ → Fin 2)
    {x : Config 2 k} {y : Config 2 m} (h : IsSeparated x y) (A : Fin k → Tensor) :
    kernel hg l k m x y A = G (k + m) (labels l m A) (Fin.append x y) := by
  rw [kernel, dite_eq_left h]
  rfl

theorem kernel_traceless (hg : IsPolarized G) (l : ℕ → Fin 2) :
    IsSymmetricTraceless (kernel hg l) := by
  intro k m x y h A i
  rw [kernel_apply hg l h, kernel_apply hg l h, kernel_apply hg l h]
  obtain ⟨_, hs, ht⟩ := slot hg l h A i
  refine ⟨(hs (A i)).trans ?_, ht⟩
  simp only [Function.update_eq_self]

private theorem append_map (f : Point 2 → Point 2) (x : Config 2 k) (y : Config 2 m) :
    Fin.append (fun i => f (x i)) (fun j => f (y j)) = f ∘ Fin.append x y := by
  funext i
  cases i using Fin.addCases <;> simp

private theorem separated_map {x : Config 2 k} {y : Config 2 m}
    (h : IsSeparated x y) {f : Point 2 → Point 2} (hf : Function.Injective f) :
    IsSeparated (fun i => f (x i)) (fun j => f (y j)) := by
  unfold IsSeparated
  rw [append_map]
  exact hf.comp h

private theorem labels_transform (l : ℕ → Fin 2) (m : ℕ) (A : Fin k → Tensor) (Q : Tensor) :
    labels l m (fun i => transform Q (A i)) =
      ScalarStressKernel.transform Q ∘ labels l m A := by
  funext i
  cases i using Fin.addCases <;> simp only [labels, Function.comp_apply, Fin.append_left,
    Fin.append_right] <;> rfl

private theorem labels_inversion (l : ℕ → Fin 2) (A : Fin k → Tensor)
    (x : Config 2 k) (y : Config 2 m) :
    labels l m (fun i => transform (inversionMatrix (x i)) (A i)) = fun i =>
      ScalarStressKernel.transform (QFTInfra.CFT.reflection (Fin.append x y i)) (labels l m A i) := by
  funext i
  cases i using Fin.addCases <;> simp only [labels, Function.comp_apply, Fin.append_left,
    Fin.append_right] <;> rfl

theorem kernel_primary (hg : IsPolarized G) (hp : G.IsPrimary (fun _ => Δ))
    (l : ℕ → Fin 2) :
    QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.IsPrimary Δ (kernel hg l) := by
  intro k m x y h A
  obtain ⟨hs, hi⟩ := hp (k + m) (labels l m A) (Fin.append x y) h
  rw [kernel_apply hg l h A]
  constructor
  · intro Q b r hQ hr
    have hinj : Function.Injective (fun u : Point 2 => r • Q.mulVec u + b) := by
      intro u v huv
      have he := smul_right_injective (Point 2) hr.ne' (add_right_cancel huv)
      have ht := congrArg Q.transpose.mulVec he
      simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using ht
    have hmap := append_map (fun u : Point 2 => r • Q.mulVec u + b) x y
    rw [kernel_apply hg l (separated_map h hinj), hmap, labels_transform]
    have hd : (∑ i, ScalarStressKernel.dimension (d := 2) (fun _ => Δ) (labels l m A i)) =
        3 * (k : ℝ) + m * Δ := by
      rw [Fin.sum_univ_add]
      simp [labels, ScalarStressKernel.dimension]
      ring
    have hsim := hs Q b r hQ hr
    rw [hd] at hsim
    exact hsim
  · intro hx hy
    have hz : ∀ i, Fin.append x y i ≠ 0 := by
      intro i
      cases i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hx i
      | right i => simpa only [Fin.append_right] using hy i
    have hinj : Function.Injective (inversion (d := 2)) := UniqueCFT.Kelvin.inv_bijective.1
    have hm : IsSeparated (fun i => (radius (x i) ^ 2)⁻¹ • x i)
        (fun j => (radius (y j) ^ 2)⁻¹ • y j) := separated_map h hinj
    have hd : (∏ i, radius (Fin.append x y i) ^
          (2 * ScalarStressKernel.dimension (d := 2) (fun _ => Δ) (labels l m A i))) =
        (∏ i, radius (x i) ^ 6) * ∏ j, radius (y j) ^ (2 * Δ) := by
      rw [Fin.prod_univ_add]
      norm_num [labels, ScalarStressKernel.dimension]
    have he (u : Point 2) : QFTModel.Ising3D.QuantumFieldTheory.radius u = radius u := rfl
    simp only [he]
    rw [kernel_apply hg l hm, labels_inversion l A x y]
    have hi' := hi hz
    rw [hd, ← append_map] at hi'
    exact hi'

/-- Ordered choice of the first two magnetic components. -/
def pair (i j : Fin 2) (n : ℕ) : Fin 2 := if n = 0 then i else j

theorem kernel_pair (hg : IsPolarized G) (i j : Fin 2)
    {u x y : Point 2} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A : Tensor) :
    kernel hg (pair i j) 1 2 ![u] ![x, y] ![A] =
      G 3 ![.inr A, .inl i, .inl j] ![u, x, y] := by
  have h : IsSeparated ![u] ![x, y] := StressTensor.separated_triple hux huy hxy
  rw [kernel_apply hg (pair i j) h]
  have hl : labels (pair i j) 2 ![A] = ![.inr A, .inl i, .inl j] := by
    funext a
    fin_cases a <;> rfl
  have hp : Fin.append ![u] ![x, y] = ![u, x, y] := by
    funext a
    fin_cases a <;> rfl
  rw [hl, hp]

end Geometry.Color

open Geometry.Color

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- The coefficient obtained from conformal covariance before taking any
Ward measurement. It may a priori depend on both spin labels. -/
def polarizedAmplitude (Δ : ℝ) (hg : IsPolarized G) (i j : Fin 2) : ℝ :=
  StressTensor.ThreePoint.coefficient Δ (kernel hg (pair i j))

/-- The conformal three-point shape holds with one coefficient for each
ordered color pair. No internal symmetry is required. -/
theorem polarized_shape (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) (i j : Fin 2)
    (u x y : Point 2) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A : Tensor) :
    G 3 ![.inr A, .inl i, .inl j] ![u, x, y] = polarizedAmplitude Δ hg i j *
      (radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)) *
      Fixed.contraction A (threePointPolarization u x y) := by
  rw [← kernel_pair hg i j hux huy hxy A]
  exact StressTensor.ThreePoint.three_point (kernel_primary hg hp (pair i j))
    (kernel_traceless hg (pair i j)) u x y hux huy hxy A

theorem threePoint_of_polarizedAmplitude (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G)
    (h : ∀ i j, polarizedAmplitude Δ hg i j = if i = j then -(3 * Δ) / (8 * Real.pi) else 0) :
    HasStressThreePoint G Δ := by
  intro i j u x y hux huy hxy A
  rw [polarized_shape hp hg i j u x y hux huy hxy A, h i j]
  by_cases he : i = j
  · rw [ite_eq_left he, ite_eq_left he]
    rfl
  · rw [ite_eq_right he, ite_eq_right he, zero_mul, zero_mul]

/-- The fully conformal specialization of the polarized amplitude. -/
def threePointAmplitude (hc : G.IsConformal (fun _ => Δ)) (i j : Fin 2) : ℝ :=
  polarizedAmplitude Δ (isPolarized_of_conserved hc.stress) i j

theorem threePoint_shape (hc : G.IsConformal (fun _ => Δ)) (i j : Fin 2)
    (u x y : Point 2) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A : Tensor) :
    G 3 ![.inr A, .inl i, .inl j] ![u, x, y] = threePointAmplitude hc i j *
      (radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)) *
      Fixed.contraction A (threePointPolarization u x y) :=
  polarized_shape hc.primary (isPolarized_of_conserved hc.stress) i j u x y hux huy hxy A

theorem threePoint_of_amplitude (hc : G.IsConformal (fun _ => Δ))
    (h : ∀ i j, threePointAmplitude hc i j = if i = j then -(3 * Δ) / (8 * Real.pi) else 0) :
    HasStressThreePoint G Δ :=
  threePoint_of_polarizedAmplitude hc.primary (isPolarized_of_conserved hc.stress) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
