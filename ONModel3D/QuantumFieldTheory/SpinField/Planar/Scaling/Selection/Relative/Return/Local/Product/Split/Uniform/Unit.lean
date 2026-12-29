module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Otherwise there would be a counterexample for every proposed input
moment. The witnesses then form a set bounded in all regular moments. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control (size_mono)
open LocalTest (regular)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

set_option maxHeartbeats 700000 in
theorem actual_far_unit (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hT : LocalTest.Approaches (finiteWeights e h h₀) cubes.box T)
    (K₀ : ℕ) {I : Type*} (J : List I) (d : ι →₀ ℕ)
    (m p w : ℕ) (hp : 2 ≤ p) :
    ∃ k s : ℕ, 2 ≤ s ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (f : regular hk) (g : I → regular hk),
      Moment.size hk k s f.val ≤ 1 → (∀ i ∈ J, Moment.size hk k s (g i).val ≤ 1) →
      ∀ x : I → Site, (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
        (∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x i‖) →
        Moment.size hk m p (covariance T f (grouped e hh J g x) d).val ≤
          (Orbit.weight w n)⁻¹ := by
  by_contra! hbad
  choose n hn f g hf hg x hx hfar hfail using
    fun k : ℕ => hbad k (k+2) (by omega) k
  let B : Set (regular hk) := {u | ∃ j, u = f j ∨ ∃ i ∈ J, u = g j i}
  have hfB (j) : f j ∈ B := ⟨j,Or.inl rfl⟩
  have hgB (j i) (hi : i ∈ J) : g j i ∈ B := ⟨j,Or.inr ⟨i,hi,rfl⟩⟩
  have hB : MomentBounded B := by
    intro k s hs
    let L := max k s
    let E : Finset (regular hk) := insert 0 ((Finset.range L).biUnion fun j =>
      insert (f j) (J.toFinset.image (g j)))
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image E (fun u => Moment.size hk k s u.val)
      (Finset.insert_nonempty ..)
    refine ⟨max 1 (Moment.size hk k s z.val),zero_le_one.trans (le_max_left ..),fun u hu => ?_⟩
    obtain ⟨j,hj⟩ := hu
    rcases le_or_gt L j with hj' | hj'
    · refine ((size_mono hs (by omega : s ≤ j+2) (le_max_left k s |>.trans hj') u).trans ?_).trans
        (le_max_left ..)
      rcases hj with rfl | ⟨i,hi,rfl⟩
      · exact hf j
      · exact hg j i hi
    have hu' : u ∈ E := by
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj',?_⟩)
      rcases hj with rfl | ⟨i,hi,rfl⟩
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (g j) (List.mem_toFinset.mpr hi))
    exact (hz u hu').trans (le_max_right ..)
  obtain ⟨C,hC,hb⟩ := actual_far_bounded he hh h₀ hT K₀ J hB ⟨f 0,hfB 0⟩ d m p (w+1) hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  obtain ⟨t,ht⟩ := exists_nat_ge C
  let j := max N t
  have hNj : N ≤ n j := (le_max_left N t).trans (hn j)
  have htj : (t:ℝ) ≤ n j := Nat.cast_le.mpr ((le_max_right N t).trans (hn j))
  have h' := hN (n j) hNj (f j) (hfB j) (g j) (hgB j) (x j) (hx j) (hfar j)
  apply (hfail j).not_ge
  refine h'.trans ?_
  have hpos : 0 < (n j:ℝ)+1 := by positivity
  have hmul : C * ((n j:ℝ)+1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hpos,one_mul]
    linarith
  rw [Orbit.weight,Orbit.weight,pow_succ,mul_inv_rev,← mul_assoc]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg hpos.le _)) hmul

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
