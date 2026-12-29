module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density

/-! Sum the spliced density over compatible pairs of interior and
exterior words, and identify both of its genuine marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference Meet.Reading
open scoped Classical

variable {A : Type} {W V S : Finset Site}

private def glue (hS : S ⊆ W) (y : ↥W → A) (z : ↥(V \ S) → A) (i : ↥V) : A :=
  if hi : i.val ∈ W then y ⟨i.val, hi⟩
  else z ⟨i.val, mem_sdiff.mpr ⟨i.property, fun hs => hi (hS hs)⟩⟩

private theorem sum_compatible [Fintype A] (h : W ⊆ V) (hS : S ⊆ W)
    (g : (↥W → A) → (↥(V \ S) → A) → ℝ) :
    (∑ x : ↥V → A, g (project h x) (project sdiff_subset x)) =
      ∑ z : ↥(V \ S) → A,
        ∑ y : ↥W → A with
          project sdiff_subset y = project (sdiff_subset_sdiff h (Subset.refl S)) z, g y z := by
  let hV : V \ S ⊆ V := sdiff_subset
  let hW : W \ S ⊆ W := sdiff_subset
  let hD : W \ S ⊆ V \ S := sdiff_subset_sdiff h (Subset.refl S)
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) hV)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  refine sum_bij' (fun x _ => project h x) (fun y _ => glue hS y z) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, congrArg (project hD) (mem_filter.mp hx).2⟩
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, funext fun i => ?_⟩
    change glue hS y z ⟨i.val, hV i.property⟩ = z i
    by_cases hi : i.val ∈ W
    · rw [glue, dite_eq_left hi]
      exact congrFun (mem_filter.mp hy).2 ⟨i.val, mem_sdiff.mpr ⟨hi, (mem_sdiff.mp i.property).2⟩⟩
    · exact dite_eq_right hi
  · intro x hx
    funext i
    by_cases hi : i.val ∈ W
    · exact dite_eq_left hi
    · rw [glue, dite_eq_right hi]
      exact (congrFun (mem_filter.mp hx).2
        ⟨i.val, mem_sdiff.mpr ⟨i.property, fun hs => hi (hS hs)⟩⟩).symm
  · intro y _
    funext i
    exact dite_eq_left i.property
  · intro x hx
    rw [(mem_filter.mp hx).2]

variable [Fintype A] [MeasurableSpace A]

theorem splice_sum (h : W ⊆ V) (hS : S ⊆ W) (p : Letters A)
    (f : (↥W → A) → (↥(V \ S) → A) → ℝ) :
    (∑ x : ↥V → A, splice p h S x * f (project h x) (project sdiff_subset x)) =
      ∑ z : ↥(V \ S) → A, entries p (V \ S) z *
        ∑ y : ↥W → A with
          project sdiff_subset y = project (sdiff_subset_sdiff h (Subset.refl S)) z,
          inside p W S y * f y z := by
  unfold splice
  simp only [mul_assoc, mul_sum]
  exact sum_compatible h hS (fun y z => entries p (V \ S) z * (inside p W S y * f y z))

variable [MeasurableSingletonClass A]

theorem splice_inner (h : W ⊆ V) (hS : S ⊆ W) (p : Letters A)
    (hp : ∀ B x, 0 < entries p B x) (f : (↥W → A) → ℝ) :
    (∑ x : ↥V → A, splice p h S x * f (project h x)) =
      ∑ y : ↥W → A, entries p W y * f y := by
  let hD : W \ S ⊆ V \ S := sdiff_subset_sdiff h (Subset.refl S)
  calc
    _ = ∑ z : ↥(V \ S) → A, entries p (V \ S) z *
        ∑ y : ↥W → A with project sdiff_subset y = project hD z,
          inside p W S y * f y := splice_sum h hS p (fun y _ => f y)
    _ = ∑ y : ↥W → A, (∑ z : ↥(V \ S) → A with project hD z = project sdiff_subset y,
        entries p (V \ S) z) * (inside p W S y * f y) := by
      simp only [sum_filter, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      by_cases hz : project hD z = project sdiff_subset y
      · simp only [hz, ↓reduceIte]
      · simp only [ite_eq_right hz, ite_eq_right (Ne.symm hz), mul_zero, zero_mul]
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      have ht := fiber p.toMeasure hD (project sdiff_subset y)
      change (∑ z : ↥(V \ S) → A with project hD z = project sdiff_subset y,
        entries p (V \ S) z) = entries p (W \ S) (project sdiff_subset y) at ht
      rw [ht, inside, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (hp _ _).ne']

theorem splice_outer (h : W ⊆ V) (hS : S ⊆ W) (p : Letters A)
    (hp : ∀ B x, 0 < entries p B x) (f : (↥(V \ S) → A) → ℝ) :
    (∑ x : ↥V → A, splice p h S x * f (project sdiff_subset x)) =
      ∑ z : ↥(V \ S) → A, entries p (V \ S) z * f z := by
  let hD : W \ S ⊆ V \ S := sdiff_subset_sdiff h (Subset.refl S)
  calc
    _ = ∑ z : ↥(V \ S) → A, entries p (V \ S) z *
        ∑ y : ↥W → A with project sdiff_subset y = project hD z,
          inside p W S y * f z := splice_sum h hS p (fun _ z => f z)
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      have ht := fiber p.toMeasure (sdiff_subset : W \ S ⊆ W) (project hD z)
      change (∑ y : ↥W → A with project sdiff_subset y = project hD z, entries p W y) =
        entries p (W \ S) (project hD z) at ht
      have hi : (∑ y : ↥W → A with project sdiff_subset y = project hD z, inside p W S y) = 1 := by
        calc
          _ = (∑ y : ↥W → A with project sdiff_subset y = project hD z, entries p W y) /
              entries p (W \ S) (project hD z) := by
            rw [sum_div]
            refine sum_congr rfl fun y hy => ?_
            rw [inside, (mem_filter.mp hy).2]
          _ = _ := by rw [ht, div_self (hp _ _).ne']
      rw [← sum_mul, hi, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
