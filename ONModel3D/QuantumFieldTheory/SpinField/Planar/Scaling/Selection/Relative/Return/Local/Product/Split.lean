module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Comparison
import Mathlib.Tactic.Ring

/-! A screened covariance can separate a single test from a product
of remote tests. The normalization uses one moment of each factor, and
the formal coefficient comparison uses the same masked shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (cut bracket)
open Recovery.Layer.Band.Tree (combine)
open LocalTest (regular times times_comm multiply finite_step regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Filter
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}

private theorem times_smul_left (c : ℝ) (f g : regular hk) :
    times (c • f) g = c • times f g := by
  rw [times_comm (c • f) g,times_comm f g]
  exact map_smul (multiply g) c f

private theorem defect_smul_left (e : Estimates hk) (n j : ℕ) (c : ℝ) (f g : regular hk) :
    defect e n j (c • f) g = c • defect e n j f g := by
  rw [defect,defect,times_smul_left,map_smul,map_smul,times_smul_left,smul_sub]

/-- Grouping arbitrarily many factors on the far side of a complete
report annulus retains the same exponential separation rate. -/
theorem finite_group (he : Screen e) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {l n j N : ℕ}, l+16 ≤ n → 17 ≤ n → n ≤ j → j ≤ N →
      ∀ (f : regular hk) (g : List (regular hk)),
        Supported (box (combine l r)) f →
        (∀ u ∈ g, Supported (box (combine N r) \ box (combine n r)) u) →
        moment 1 (defect e n j f (product e g)) ≤
          (C*(1+(n:ℝ))+2) * Real.exp (-(c*((n:ℝ)-l))) * moment 4 f *
            (g.map fun u => moment (2^g.length*2) u).prod := by
  obtain ⟨C,c,hC,hc,h⟩ := he
  refine ⟨C,c,hC,hc,?_⟩
  intro l n j N hl hn hj hN f g hf hg
  let G := product e g
  have hG := product_supported e g hg
  have hM := product_moment e g (p := 2) (P := 2^g.length*2) (by decide) le_rfl
  let a := moment 4 f
  by_cases ha : a = 0
  · have hf₀ : f = 0 := by
      apply Subtype.ext
      apply norm_eq_zero.mp
      have h₀ := Moment.two_le (q := q) (by decide : 2 ≤ 4) (regular_moment f 4)
      exact le_antisymm (h₀.trans_eq ha) (norm_nonneg _)
    have hz : defect e n j (0 : regular hk) G = 0 := by
      simpa only [zero_smul] using defect_smul_left e n j 0 (0 : regular hk) G
    rw [hf₀,hz,moment_zero,moment_zero,mul_zero,zero_mul]
  have ha₀ : 0 < a := lt_of_le_of_ne (moment_nonneg 4 f) (Ne.symm ha)
  let u := a⁻¹ • f
  have hu : moment 4 u = 1 := by
    rw [moment_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le)]
    exact inv_mul_cancel₀ ha
  have hfu : f = a • u := (smul_inv_smul₀ ha _).symm
  have hs := h hl hn hj hN u G (hf.smul a⁻¹) hG
  rw [hu,one_pow,mul_one] at hs
  have heq : moment 1 (defect e n j f G) = a * moment 1 (defect e n j u G) := by
    conv_lhs => rw [hfu]
    rw [defect_smul_left,moment_smul,Real.norm_of_nonneg ha₀.le]
  rw [heq]
  refine (mul_le_mul_of_nonneg_left hs ha₀.le).trans ?_
  calc
    _ = (C*(1+(n:ℝ))+2)*Real.exp (-(c*((n:ℝ)-l)))*a*moment 2 G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

variable {ι : Type*} [DecidableEq ι] {h : Row ι hk} {k : ℕ}

private theorem product_away {S : Type*} (s : List S) (g : S → ℕ → regular hk)
    (i : Fin (k+1)) (hg : ∀ j ∈ s, Away i (g j)) :
    Away i (fun n => product e (s.map fun j => g j n)) := by
  induction s with
  | nil =>
    exact .of_forall fun n => ⟨0,Supported.one e _⟩
  | cons j s ih =>
    exact (hg j (List.mem_cons_self ..)).times
      (ih fun l hl => hg l (List.mem_cons_of_mem j hl))

theorem masked_groups (s : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {U : Finset (Fin (k+1))} {d : ι →₀ ℕ} (hU : d.degree < U.card)
    (hE : ∀ i ∈ U, Early i) {f : ℕ → regular hk} (hf : Moderate f)
    (hF : ∀ i ∈ U, Inside (innerBox r i) f)
    {S : Type*} (J : List S) (g : S → ℕ → regular hk)
    (hg : ∀ j ∈ J, Moderate (g j)) (hG : ∀ i ∈ U, ∀ j ∈ J, Away i (g j)) :
    Small (bracket (cut s e h₀ (∅ : Finset (Fin (k+1)))) s.window
      f (fun n => product e (J.map fun j => g j n)) d) :=
  Variation.outside s he hh h₀ hU hE hf hF (product_moderate e J g hg)
    (fun i hi => product_away J g i (hG i hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
