module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel.Limit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounds for two insertions at an arbitrary relative radius

Work on differences. No localization of the common translation or
decay bound uniform in the scaling exponent is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Stress.Geometry (radius_smul continuous_radius radius_neg)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {m : ℕ} {δ L : ℝ}

namespace Kernel

private theorem price {Y : Type*} [TopologicalSpace Y] {U : Set Y} {F : Y → ℝ}
    (hc : IsCompact U) (hf : ContinuousOn F U) (hp : ∀ x ∈ U, 0 < F x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ U, F x ∈ Set.Ioo c C := by
  by_cases h : U.Nonempty
  · obtain ⟨a,ha,hl⟩ := hc.exists_isMinOn h hf
    obtain ⟨b,hb,hu⟩ := hc.exists_isMaxOn h hf
    refine ⟨F a/2,F b+1,half_pos (hp a ha),by linarith only [hp b hb],fun x hx => ?_⟩
    exact ⟨(half_lt_self (hp a ha)).trans_le (hl hx), (hu hx).trans_lt (lt_add_one _)⟩
  exact ⟨1,1,one_pos,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩

private theorem at_pair (s : Spacing) (a : Spacing) (x y : Site)
    (hmin : δ * s.val ≤ radius (Stress.position a x - Stress.position a y))
    (hmax : radius (Stress.position a x - Stress.position a y) ≤ L * s.val)
    (hL : 0 < L) :
    normalize s (Stress.position a ∘ ![x-y,0]) ∈ region 2 δ L := by
  have hs : Stress.position a (x-y) = Stress.position a x - Stress.position a y := by
    ext i
    simp [Stress.position,mul_sub]
  have hz : Stress.position a 0 = 0 := by ext i; simp [Stress.position]
  apply mem
  · intro r
    fin_cases r
    · simpa [hs] using hmax
    · simpa [hz,radius] using
        (mul_pos hL s.property).le
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa [hz,hs] using hmin
  · change δ * s.val ≤ radius (Stress.position a 0 - Stress.position a (x-y))
    rw [hz,zero_sub,radius_neg,hs]
    exact hmin
  exact (hij rfl).elim

end Kernel

open Kernel

theorem two
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
    (hδ : 0 < δ) (hL : 0 < L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, ∀ᶠ i in atTop,
      let s := clock j
      let a := reciprocal (u i) (h.pos i)
      let b := (scale ν S f Q hh a).val * s.val ^ dimension f Q
      ∀ x y : Site, δ * s.val ≤ radius (Stress.position a x - Stress.position a y) →
      radius (Stress.position a x - Stress.position a y) ≤ L * s.val →
      c ≤ b^2 * twoPoint ν (x-y) ∧ b^2 * twoPoint ν (x-y) ≤ C := by
  let F (z : Config 2 2) := 2 * normalizedKernel Q 2 ![0,0] z
  have hp : ∀ x ∈ region 2 δ L, 0 < F x := by
    intro z hz
    have hi := injective hδ hz
    have hn : z 0 ≠ z 1 := hi.ne (by decide)
    have he : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
    have ht := Equator.Rigid.normalized_twoPoint hν hS hf (cluster h) (positive hh)
      (hw.primary hν hS hf (cluster h)).2.1 0 0 _ _ hn
    unfold F
    rw [he,ht,ite_eq_left rfl]
    exact mul_pos two_pos (Real.rpow_pos_of_pos
      (Stress.Geometry.radius_pos (sub_ne_zero.mpr hn)) _)
  obtain ⟨c,C,hc,hC,hx⟩ := Kernel.price (compact δ hL 2)
    (continuousOn_const.mul (continuous_component hν hS hf h hδ ![0,0])) hp
  refine ⟨c,C,hc,hC,?_⟩
  let a i := reciprocal (u i) (h.pos i)
  let b j i := (scale ν S f Q hh (a i)).val * (clock j).val ^ dimension f Q
  let d j i (p : Site × Site) := normalize (clock j)
    (Stress.position (a i) ∘ ![p.1 - p.2,0])
  let g j i (p : Site × Site) := b j i ^ 2 * twoPoint ν (p.1-p.2)
  have hd : ∀ j, ∀ᶠ i in atTop, ∀ p, d j i p ∈ region 2 δ L → g j i p ∈ Set.Ioo c C := by
    refine uniform hL isOpen_Ioo hx ?_
    intro j k hk p z hz ht
    refine ((component hν hS hf hw h hh (clock j) hk ![0,0]
      (injective hδ hz) (x := fun i => ![(p i).1-(p i).2,0]) ht).const_mul 2).congr ?_
    intro i
    have hi (x : Site) : spinMoment ν ![0,0] ![x,0] = twoPoint ν x / 2 := by
      let h₀ := Mesh.input_of_free hν
      simp only [spinMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [h₀.symmetric.coordinate_pair h₀.reflected.stationary,
        ← Threshold.twoPoint_eq,← Threshold.twoPoint_neg hν (0-x),neg_sub,sub_zero]
      norm_num
    refine (congrArg (fun z => 2 * (b j (k i)^2 * z))
      (hi ((p i).1-(p i).2))).trans ?_
    unfold g
    ring
  intro j
  filter_upwards [hd j] with i hi
  dsimp only
  intro x y h₁ h₂
  have hv := hi (x,y) (at_pair (clock j) (a i) x y h₁ h₂ hL)
  exact ⟨hv.1.le,hv.2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
