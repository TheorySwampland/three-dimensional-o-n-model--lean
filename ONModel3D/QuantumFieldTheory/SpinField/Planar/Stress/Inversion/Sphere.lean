module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Diameter

/-! Spherical reflection of two magnetic points against an arbitrary
mixed exterior word. The exterior word has a fixed number of stresses.
Only inversion through that order enters the chart calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


/-- Exterior spectators become a positive-time word after reflection.
There is no transformation depending on the direction of the diameter. -/
def exterior (l : Fin n → Fin 2 ⊕ Tensor) (hy : Function.Injective y)
    (ho : ∀ i, 1 < radius (y i)) : Word where
  length := n
  label := transform frame ∘ reflected l (shift axisTime y)
  point := frame.mulVec ∘ Insertion.Radial.chart ∘ y
  distinct := frame_injective.comp (Insertion.Radial.chart_injective.comp hy)
  positive := by
    intro i
    have hn : y i ≠ 0 := fun e => by
      have h := ho i
      norm_num [e, radius] at h
    have hi := Insertion.Radial.inv_ne hn
    have hu : radius (inversion (y i)) < 1 := by
      rw [Insertion.Radial.inv_radius hn]
      exact (inv_lt_one₀ (radius_pos hn)).mpr (ho i)
    have he := Insertion.Radial.chart_mirror hi hu
    rw [Insertion.Radial.inv_twice] at he
    change 0 < frame.mulVec (Insertion.Radial.chart (y i)) 0
    change Insertion.Radial.chart (y i) = frame.mulVec _ at he
    rw [he, frame_twice]
    exact Insertion.Radial.chart_positive hu

theorem paired_magnetic
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x) (a b : Insertion.Radial.Word) :
    reflectedPairing G a.positive b.positive =
      reflectedPairing (magneticExtension K) a.positive b.positive := by
  have hd := distinct_pair a.positive b.positive
  have hl : Fin.append (transform frame ∘ a.positive.label) b.positive.label =
      Sum.inl (β := Tensor) ∘ Fin.append a.label b.label := by
    rw [Insertion.Radial.map_append]
    rfl
  change G _ (Fin.append (transform frame ∘ a.positive.label) b.positive.label) _ =
    magneticExtension K _ (Fin.append (transform frame ∘ a.positive.label) b.positive.label) _
  rw [hl]
  exact (hm _ (Fin.append a.label b.label) _ hd).trans
    (congrFun (magneticExtension_spin K _ (Fin.append a.label b.label)) _).symm

theorem paired_shell
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) (i j : Fin 2) :
    let a := diameter hh h1 u i
    let b := diameter hh h1 v j
    h ^ (2 * Δ) / a.poleScale Δ * (h ^ (2 * Δ) / b.poleScale Δ) *
      reflectedPairing G a.positive b.positive =
      K 4 ![i, i, j, j] ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)] := by
  intro a b
  rw [paired_magnetic hm, Insertion.Radial.chart_pairing hc,
    ← Shear.scaled_pairing (G := magneticExtension K) (fun l x _ =>
      congrFun (magneticExtension_spin K 4 l) x) hh h1 u v i j (Δ := Δ)]
  have ha := (a.poleScale_pos Δ).ne'
  have hb := (b.poleScale_pos Δ).ne'
  field_simp
  rfl

private theorem chart_pair_injective {p q : Point 2} (hp : radius p < 1)
    (hq : radius q < 1) (hpq : p ≠ q) (hy : Function.Injective y)
    (ho : ∀ i, 1 < radius (y i)) :
    Function.Injective (Fin.cons p (Fin.cons q y)) := by
  have h (z : Point 2) (hz : radius z < 1) : Function.Injective (Fin.cons z y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hy⟩
    rintro ⟨i, rfl⟩
    exact (ho i).not_ge hz.le
  exact injective_pair (h p hp) (h q hq) hpq

theorem paired_exterior
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hl : count l = k) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (hh : 0 < h) (h1 : h < 1) (u : Direction) (i : Fin 2) :
    reflectedPairing G (diameter hh h1 u i).positive (exterior l hy ho) =
      (diameter hh h1 u i).poleScale Δ * factor Δ l (shift axisTime y) *
        G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))
          (Fin.cons (h • u.val) (Fin.cons (-(h • u.val)) y)) := by
  let a := diameter hh h1 u i
  let p := h • u.val
  let q := -p
  let L : Fin (n + 2) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (Fin.cons (.inl i) l)
  let Y : Config 2 (n + 2) := Fin.cons p (Fin.cons q y)
  have hp : radius p < 1 := a.inside (0 : Fin 2)
  have hq : radius q < 1 := a.inside (1 : Fin 2)
  have hpq : p ≠ q := a.distinct.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hd : Function.Injective Y := chart_pair_injective hp hq hpq hy ho
  have hn : ∀ j, Y j + axisTime ≠ 0 := by
    intro j
    apply Insertion.Radial.shift_ne
    cases j using Fin.cases with
    | zero => exact hp.ne
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hq.ne
      | succ j => exact (ho j).ne'
  have hc := shifted_inverts ht (hi _ L ((count_pair l i).trans hl)) hd hn
    (-((1/2 : ℝ) • axisTime))
  have hframe := hf _ (reflected L (shift axisTime Y)) _ (Insertion.Radial.chart_injective.comp hd)
  have hw := hframe.trans hc
  have hfactor : factor Δ L (shift axisTime Y) =
      a.poleScale Δ * factor Δ l (shift axisTime y) := by
    change factor Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l))
      (shift axisTime (Fin.cons p (Fin.cons q y))) =
      (∏ j : Fin 2, radius (![p, q] j + axisTime) ^ (2 * Δ)) * _
    rw [shift_cons, shift_cons, Fin.prod_univ_two]
    simp only [factor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, dimension,
      cons_val_zero, cons_val_one, mul_assoc]
  rw [hfactor] at hw
  have hg : reflectedPairing G a.positive (exterior l hy ho) =
      G _ (transform frame ∘ reflected L (shift axisTime Y))
        (frame.mulVec ∘ (Insertion.Radial.chart ∘ Y)) := by
    let P := Insertion.Radial.chart p
    let Q := Insertion.Radial.chart q
    have ha : a.positive =
        doublet i (x := frame.mulVec P) (y := frame.mulVec Q)
          (by rw [frame_time]; exact neg_neg_of_pos (Insertion.Radial.chart_positive hp))
          (by rw [frame_time]; exact neg_neg_of_pos (Insertion.Radial.chart_positive hq))
          (frame_injective.ne (Insertion.Radial.chart_injective.ne hpq)) := by
      change PositiveWord.mk 2 _ (Insertion.Radial.chart ∘ ![p,q]) _ _ = PositiveWord.mk 2 _ _ _ _
      simp only [frame_twice]
      congr 1 <;> funext j <;> fin_cases j <;> rfl
    rw [ha, doublet_pair]
    simp only [Y, L, shift_cons, reflected_cons, Fin.comp_cons]
    rfl
  exact hg.trans hw

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
