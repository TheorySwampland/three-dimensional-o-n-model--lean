module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# Finite differences of radial powers

One step compares a width with twice that width. Its multiplier
removes one exponent of the fixed finite radial expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def step (d : ℝ) (u : ℝ → E) (h : ℝ) : E :=
  u h - (2 : ℝ) ^ (-d) • u (h * 2)

def applyList : List ℝ → (ℝ → E) → ℝ → E
  | [], u => u
  | d :: l, u => step d (applyList l u)

def cancel (s : Finset ℝ) (u : ℝ → E) (h : ℝ) : E :=
  applyList s.toList u h

@[simp] theorem applyList_nil (u : ℝ → E) : applyList [] u = u := rfl

@[simp] theorem applyList_cons (d : ℝ) (l : List ℝ) (u : ℝ → E) :
    applyList (d :: l) u = step d (applyList l u) := rfl

theorem map_applyList (T : E →L[ℝ] F) (l : List ℝ) (u : ℝ → E) (h : ℝ) :
    T (applyList l u h) = applyList l (T ∘ u) h := by
  induction l generalizing h with
  | nil => rfl
  | cons d l ih => simp only [applyList_cons, step, map_sub, map_smul, ih]

theorem map_cancel (T : E →L[ℝ] F) (s : Finset ℝ) (u : ℝ → E) (h : ℝ) :
    T (cancel s u h) = cancel s (T ∘ u) h := map_applyList T s.toList u h

theorem applyList_sub (l : List ℝ) (u v : ℝ → E) (h : ℝ) :
    applyList l (fun t => u t - v t) h = applyList l u h - applyList l v h := by
  induction l generalizing h with
  | nil => rfl
  | cons d l ih =>
    simp only [applyList_cons, step, ih, smul_sub]
    abel

theorem applyList_sum {ι : Type*} (s : Finset ι) (l : List ℝ)
    (u : ι → ℝ → E) (h : ℝ) :
    applyList l (fun t => ∑ i ∈ s, u i t) h = ∑ i ∈ s, applyList l (u i) h := by
  induction l generalizing h with
  | nil => rfl
  | cons d l ih =>
    simp only [applyList_cons, step, ih, Finset.smul_sum, Finset.sum_sub_distrib]

theorem applyList_power (l : List ℝ) (a : ℝ) (v : E) {h : ℝ} (hh : 0 < h) :
    applyList l (fun t => t ^ a • v) h =
      (h ^ a * (l.map fun d => 1 - (2 : ℝ) ^ (-d) * (2 : ℝ) ^ a).prod) • v := by
  induction l generalizing h with
  | nil => simp
  | cons d l ih =>
    rw [applyList_cons, step, ih hh, ih (by positivity), List.map_cons, List.prod_cons,
      Real.mul_rpow hh.le (by norm_num), smul_smul, ← sub_smul]
    congr 1
    ring

theorem cancel_power {d h : ℝ} {s : Finset ℝ} (hd : d ∈ s)
    (hh : 0 < h) (v : E) : cancel s (fun t => t ^ d • v) h = 0 := by
  rw [cancel, applyList_power _ _ _ hh]
  have hz : (0 : ℝ) ∈ s.toList.map (fun a => 1 - (2 : ℝ) ^ (-a) * (2 : ℝ) ^ d) := by
    refine List.mem_map.mpr ⟨d, Finset.mem_toList.mpr hd, ?_⟩
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, sub_self]
  rw [List.prod_eq_zero hz, mul_zero, zero_smul]

theorem cancel_sum (s : Finset ℝ) (v : ℝ → E) {h : ℝ} (hh : 0 < h) :
    cancel s (fun t => ∑ d ∈ s, t ^ d • v d) h = 0 := by
  rw [cancel, applyList_sum s s.toList (fun d t => t ^ d • v d)]
  exact Finset.sum_eq_zero fun d hd => cancel_power hd hh (v d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
