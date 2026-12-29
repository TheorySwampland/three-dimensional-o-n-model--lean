module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Quadrature

/-! # Polynomial paths in real modules

A radial path is recorded in the power basis. An arbitrary vector
space is enough, including one sitting inside a Hilbert space with
a stronger topology. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Finset

variable {E F G ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] {n m : ℕ} {f : ℝ → E} {g : ℝ → F}

def Radial (n : ℕ) (f : ℝ → E) : Prop :=
  ∃ p : ℕ → E, ∀ t : ℝ, f t = ∑ k ∈ range (n+1), t^k • p k

namespace Radial

theorem const (n : ℕ) (x : E) : Radial n (fun _ => x) := by
  refine ⟨fun k => if k = 0 then x else 0,?_⟩
  intro t
  simp [smul_ite]

theorem power {k : ℕ} (hk : k ≤ n) (x : E) : Radial n (fun t : ℝ => t^k • x) := by
  refine ⟨fun i => if i = k then x else 0,?_⟩
  intro t
  simp [smul_ite,hk]

theorem mono (hf : Radial n f) (hn : n ≤ m) : Radial m f := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨fun k => if k ≤ n then p k else 0,fun t => (hp t).trans ?_⟩
  rw [← sum_subset (range_mono (Nat.succ_le_succ hn))
    (f := fun k => t^k • (if k ≤ n then p k else 0)) (by
      intro k _ hk
      rw [mem_range_succ_iff] at hk
      simp [hk])]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range_succ_iff.mp hi)]

theorem add {g : ℝ → E} (hf : Radial n f) (hg : Radial n g) :
    Radial n (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun t => by simp only [hp,hq,Pi.add_apply,smul_add,sum_add_distrib]⟩

theorem sum (s : Finset ι) {u : ι → ℝ → E} (hu : ∀ i ∈ s, Radial n (u i)) :
    Radial n (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const n (0:E))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun j hj => hu j (mem_insert_of_mem hj))

theorem map (hf : Radial n f) (L : E →ₗ[ℝ] F) :
    Radial n (fun t => L (f t)) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨fun k => L (p k),fun t => by simp only [hp,map_sum,map_smul]⟩

theorem neg (hf : Radial n f) : Radial n (fun t => -f t) :=
  hf.map (-LinearMap.id)

theorem sub {g : ℝ → E} (hf : Radial n f) (hg : Radial n g) :
    Radial n (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear (hf : Radial n f) (hg : Radial m g) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Radial (n+m) (fun t => B (f t) (g t)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have hd (t : ℝ) : B (f t) (g t) = ∑ k ∈ range (n+1), ∑ j ∈ range (m+1),
      t^(k+j) • B (p k) (q j) := by
    rw [hp,hq,map_sum B,LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact sum_congr rfl fun j _ => by
      rw [map_smul B,LinearMap.smul_apply,map_smul,smul_smul,pow_add]
  simp_rw [hd]
  apply sum
  intro i hi
  apply sum
  intro j hj
  exact power (Nat.add_le_add (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj)) _

open Matrix

/-- The k-th coefficient can be read as a fixed linear combination
of a chosen set of n+1 distinct values. -/
theorem recover (z : Fin (n+1) → ℝ) (hz : Function.Injective z) (k : ℕ) :
    ∃ w : Fin (n+1) → ℝ, ∀ p : ℕ → E, ∀ h : ℝ → E,
      (∀ t : ℝ, h t = ∑ j ∈ range (n+1), t^j • p j) → k ≤ n →
      ∑ i, w i • h (z i) = p k := by
  have hu : IsUnit (vandermonde z) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
    exact hz
  obtain ⟨w,hw⟩ := vecMul_surjective_iff_isUnit.mpr hu fun j => if j.val = k then 1 else 0
  refine ⟨w,?_⟩
  intro p u hp hk
  have hh (j : ℕ) (hj : j ≤ n) : ∑ i, w i * z i ^ j = if j=k then (1:ℝ) else 0 :=
    congrFun hw ⟨j,Nat.lt_succ_of_le hj⟩
  simp_rw [hp,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  have he : ∀ j ∈ range (n+1),
      ∑ i, (w i * z i ^ j) • p j = (if j=k then p j else 0) := by
    intro j hj
    rw [← Finset.sum_smul,hh j (mem_range_succ_iff.mp hj)]
    simp [ite_smul]
  rw [sum_congr rfl he]
  simp [hk]

theorem interpolate (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    ∃ w : ℕ → Fin (n+1) → ℝ, ∀ {f : ℝ → E}, Radial n f → ∀ t, f t =
        ∑ j ∈ range (n+1), t^j • ∑ i, w j i • f (Quadrature.node n i) := by
  have hi : Function.Injective (Quadrature.node n) := by
    intro i j h
    unfold Quadrature.node at h
    apply Fin.ext
    exact Nat.cast_injective (div_left_inj₀ (by positivity : (n+1:ℝ) ≠ 0) |>.mp h)
  choose w hw using recover (E := E) (Quadrature.node n) hi
  refine ⟨w,?_⟩
  intro g hg
  obtain ⟨p,hp⟩ := hg
  intro t
  rw [hp]
  exact sum_congr rfl fun j hj => congrArg (t^j • ·)
    (hw j p g hp (mem_range_succ_iff.mp hj)).symm

theorem of_injective (L : E →ₗ[ℝ] F) (hL : Function.Injective L)
    (h : Radial n (fun t => L (f t))) : Radial n f := by
  obtain ⟨w,hw⟩ := interpolate n F
  refine ⟨fun j => ∑ i, w j i • f (Quadrature.node n i),fun t => hL ?_⟩
  simpa only [map_sum,map_smul] using hw h t

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
