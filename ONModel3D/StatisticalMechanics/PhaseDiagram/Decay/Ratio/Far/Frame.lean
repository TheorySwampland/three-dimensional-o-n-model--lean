module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Field

/-! A traceless tensor is seen from the planes orthogonal to finitely many directions
which control the trace of any positive matrix, arrival/project.md, section
用多个正交补确定一个无迹张量. Three colours are enough. A frame consists of a
direction and of two orthogonal vectors in its orthogonal plane, through which the
tensor is read without its trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Finset

abbrev Color := Fin 3 → ℝ
abbrev Table := Fin 3 → Fin 3 → ℝ

/-- The bilinear form of a table. -/
def form (C : Table) (x y : Color) : ℝ := ∑ k, ∑ l, x k * C k l * y l

/-- A symmetric positive table. -/
structure IsPositive (C : Table) : Prop where
  symm : ∀ k l, C k l = C l k
  nonneg : ∀ x, 0 ≤ form C x x

/-- A direction and two orthogonal vectors in its orthogonal plane. -/
structure IsFrame (F : Color × Color × Color) : Prop where
  first : ∑ k, F.1 k * F.2.1 k = 0
  second : ∑ k, F.1 k * F.2.2 k = 0
  third : ∑ k, F.2.1 k * F.2.2 k = 0

theorem form_smul (s : ℝ) (C : Table) (x y : Color) :
    form (fun k l => s * C k l) x y = s * form C x y := by
  simp only [form, Finset.mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem IsPositive.null {C : Table} (h : IsPositive C) {e : Color} (he : form C e e = 0) (y : Color) :
    form C e y = 0 := by
  by_contra hy
  have h1 := h.nonneg fun k => -((form C y y + 1) / (2 * form C e y)) * e k + y k
  have h2 : form C (fun k => -((form C y y + 1) / (2 * form C e y)) * e k + y k)
      (fun k => -((form C y y + 1) / (2 * form C e y)) * e k + y k) =
      ((form C y y + 1) / (2 * form C e y)) ^ 2 * form C e e -
        2 * ((form C y y + 1) / (2 * form C e y)) * form C e y + form C y y := by
    generalize (form C y y + 1) / (2 * form C e y) = s
    simp only [form, Fin.sum_univ_three]
    rw [h.symm 1 0, h.symm 2 0, h.symm 2 1]
    ring
  rw [h2, he, mul_zero, zero_sub] at h1
  have h3 : 2 * ((form C y y + 1) / (2 * form C e y)) * form C e y = form C y y + 1 := by
    field_simp
  linarith

/-- A frame which reads the tensor can be turned until its direction is charged. -/
theorem turn_frame {C H : Table} (hC : IsPositive C)
    {e u v : Color} (hF : IsFrame (e, u, v)) (he : 0 < ∑ k, e k * e k) (hu : 0 < form C u u)
    (hr : form H u v ≠ 0) : ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
  rcases (hC.nonneg e).eq_or_lt with h0 | h0
  · have h1 := hC.null h0.symm
    have key (t : ℝ) (ht : t ^ 2 = 1)
        (hs : (∑ k, e k * e k) * form H u v - t * (∑ k, u k * u k) * form H e v ≠ 0) :
        ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
      refine ⟨(fun k => e k + t * u k,
        fun k => (∑ k, e k * e k) * u k - t * (∑ k, u k * u k) * e k, v), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · have := hF.first
        simp only [Fin.sum_univ_three] at this ⊢
        linear_combination (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 -
          t ^ 2 * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2)) * this
      · have h2 := hF.second
        have h3 := hF.third
        simp only [Fin.sum_univ_three] at h2 h3 ⊢
        linear_combination h2 + t * h3
      · have h2 := hF.second
        have h3 := hF.third
        simp only [Fin.sum_univ_three] at h2 h3 ⊢
        linear_combination (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) * h3 -
          t * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * h2
      · have h2 : form C (fun k => e k + t * u k) (fun k => e k + t * u k) =
            form C e e + 2 * t * form C e u + t ^ 2 * form C u u := by
          simp only [form, Fin.sum_univ_three]
          rw [hC.symm 1 0, hC.symm 2 0, hC.symm 2 1]
          ring
        change 0 < form C (fun k => e k + t * u k) (fun k => e k + t * u k)
        rw [h2, h1 u, ht]
        linarith
      · have h2 : form H (fun k => (∑ k, e k * e k) * u k - t * (∑ k, u k * u k) * e k) v =
            (∑ k, e k * e k) * form H u v - t * (∑ k, u k * u k) * form H e v := by
          generalize (∑ k, e k * e k) = a
          generalize (∑ k, u k * u k) = b
          simp only [form, Fin.sum_univ_three]
          ring
        change form H (fun k => (∑ k, e k * e k) * u k - t * (∑ k, u k * u k) * e k) v ≠ 0
        rwa [h2]
    by_cases hs : (∑ k, e k * e k) * form H u v - 1 * (∑ k, u k * u k) * form H e v = 0
    · refine key (-1) (by norm_num) fun h2 => ?_
      have : (∑ k, e k * e k) * form H u v = 0 := by linarith
      exact (mul_ne_zero he.ne' hr) this
    · exact key 1 (by norm_num) hs
  · exact ⟨(e, u, v), hF, h0, hr⟩

theorem swap_frame {H : Table} (hH : ∀ k l, H k l = H l k) (u v : Color) :
    form H v u = form H u v := by
  simp only [form, Fin.sum_univ_three]
  rw [hH 1 0, hH 2 0, hH 2 1]
  ring

/-- Two vectors which read the tensor and carry the positive matrix give a frame. -/
theorem pair_frame {C H : Table} (hC : IsPositive C) (hH : ∀ k l, H k l = H l k)
    {e u v : Color} (hF : IsFrame (e, u, v)) (he : 0 < ∑ k, e k * e k)
    (hp : 0 < form C e e ∨ 0 < form C u u + form C v v) (hr : form H u v ≠ 0) :
    ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
  rcases hp with hp | hp
  · exact ⟨(e, u, v), hF, hp, hr⟩
  · by_cases hu : 0 < form C u u
    · exact turn_frame hC hF he hu hr
    · refine turn_frame hC (e := e) (u := v) (v := u) ⟨hF.second, hF.first, ?_⟩ he
        (by linarith) (by rwa [swap_frame hH])
      rw [← hF.third]
      exact sum_congr rfl fun k _ => mul_comm _ _

/-- The coordinate vector. -/
def ray (k : Fin 3) : Color := fun l => if l = k then 1 else 0

theorem dot_ray (k l : Fin 3) (h : k ≠ l) : ∑ m, ray k m * ray l m = 0 := by
  simp [ray, h.symm]

theorem form_ray (C : Table) (k l : Fin 3) : form C (ray k) (ray l) = C k l := by
  simp [form, ray]

theorem triple : ∀ k l n : Fin 3, k ≠ l → k ≠ n → l ≠ n → (univ : Finset (Fin 3)) = {k, l, n} := by
  decide

theorem exists_frame {C H : Table} (hC : IsPositive C) (ht : 0 < ∑ k, C k k)
    (hH : ∀ k l, H k l = H l k) (h0 : ∑ k, H k k = 0) (hne : H ≠ 0) :
    ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
  have hs (k l n : Fin 3) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) :
      0 < C k k + C l l + C n n := by
    rw [triple k l n hkl hkn hln, sum_insert (by simp [hkl, hkn]), sum_insert (by simp [hln]),
      sum_singleton] at ht
    linarith
  have off (k l n : Fin 3) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) (hr : H k l ≠ 0) :
      ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
    refine pair_frame hC hH (e := ray n) (u := ray k) (v := ray l) ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
    · exact dot_ray n k hkn.symm
    · exact dot_ray n l hln.symm
    · exact dot_ray k l hkl
    · simp [ray]
    · rw [form_ray, form_ray, form_ray]
      have := hs k l n hkl hkn hln
      by_contra hc
      push Not at hc
      linarith
    · rwa [form_ray]
  have diag (k l n : Fin 3) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) (hr : H k k ≠ H l l) :
      ∃ F, IsFrame F ∧ 0 < form C F.1 F.1 ∧ form H F.2.1 F.2.2 ≠ 0 := by
    refine pair_frame hC hH (e := ray n) (u := ray k + ray l) (v := ray k - ray l)
      ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
    · have h1 := dot_ray n k hkn.symm
      have h2 := dot_ray n l hln.symm
      simp only [Fin.sum_univ_three, Pi.add_apply] at h1 h2 ⊢
      linarith
    · have h1 := dot_ray n k hkn.symm
      have h2 := dot_ray n l hln.symm
      simp only [Fin.sum_univ_three, Pi.sub_apply] at h1 h2 ⊢
      linarith
    · have h1 : ∑ m, ray k m * ray k m = 1 := by simp [ray]
      have h2 : ∑ m, ray l m * ray l m = 1 := by simp [ray]
      simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
      linarith
    · simp [ray]
    · have h2 : form C (ray k + ray l) (ray k + ray l) + form C (ray k - ray l) (ray k - ray l) =
          2 * (form C (ray k) (ray k) + form C (ray l) (ray l)) := by
        simp only [form, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
        ring
      rw [h2, form_ray, form_ray, form_ray]
      have := hs k l n hkl hkn hln
      by_contra hc
      push Not at hc
      linarith
    · have : form H (ray k + ray l) (ray k - ray l) = form H (ray k) (ray k) -
          form H (ray k) (ray l) + form H (ray l) (ray k) - form H (ray l) (ray l) := by
        simp only [form, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
        ring
      rw [this, form_ray, form_ray, form_ray, form_ray, hH l k, sub_add_cancel]
      exact sub_ne_zero.mpr hr
  by_contra hcon
  refine hne ?_
  have o (k l n : Fin 3) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) : H k l = 0 := by
    by_contra h; exact hcon (off k l n hkl hkn hln h)
  have d (k l n : Fin 3) (hkl : k ≠ l) (hkn : k ≠ n) (hln : l ≠ n) : H k k = H l l := by
    by_contra h; exact hcon (diag k l n hkl hkn hln h)
  have h01 := d 0 1 2 (by decide) (by decide) (by decide)
  have h02 := d 0 2 1 (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three] at h0
  have hz : H 0 0 = 0 := by linarith
  funext k l
  fin_cases k <;> fin_cases l
  · exact hz
  · exact o 0 1 2 (by decide) (by decide) (by decide)
  · exact o 0 2 1 (by decide) (by decide) (by decide)
  · exact o 1 0 2 (by decide) (by decide) (by decide)
  · exact h01 ▸ hz
  · exact o 1 2 0 (by decide) (by decide) (by decide)
  · exact o 2 0 1 (by decide) (by decide) (by decide)
  · exact o 2 1 0 (by decide) (by decide) (by decide)
  · exact h02 ▸ hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
