module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Source

/-! A submacroscopic displacement of a priced positive source
preserves every fixed-radius price. Both signs are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Wall.Separation.Patch (Reading)
open Stress.Fixed (IsBoundedObservable prediction shift_dependsOn)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Infinity (product_price)
open Stress.Fixed.Gap.Compact (ApartAt)
open PhaseDiagram.Pressure (box_mem_iff)
open Delete.Exterior (radius_limit)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Y : ι → Reading}
    {v : ι → ℤ} {m : ℤ} {q r : ℕ} {c : ℝ}

def slide (m : ℤ) (X : Reading) : Reading := X ∘ shift (Pi.single 2 m)

theorem within_box (hr : |m| + q ≤ (r:ℤ)) :
    move (Pi.single 2 m) (box q) ⊆ box r := by
  intro y hy
  refine (box_mem_iff _ _).mpr fun i => ?_
  have ht := Stiffness.Geometry.mem_move_box.mp hy i
  simp only [Pi.single_apply,abs_le] at ht
  have := le_abs_self m
  have := neg_le_abs m
  have := abs_nonneg m
  split at ht <;> omega

theorem slide_price :
    ∃ D > (0:ℝ), ∀ {q r : ℕ} {m : ℤ}, 2 ≤ q → |m| + 4*q < (r:ℤ) →
      ∀ {X : Reading}, IsBoundedObservable X → DependsOn X (box q : Set Site) →
        prediction (slide m X) r ≤ D * prediction X q := by
  obtain ⟨D,hD,hc⟩ := cost_inner Current.bounded_twist
  refine ⟨D,hD,?_⟩
  intro q r m hq hr X hx hs
  let x : Fin 1 → Site := fun _ => Pi.single 2 m
  have ha : ApartAt x (fun _ => q) := fun i j h => (h (Subsingleton.elim i j)).elim
  have := abs_nonneg m
  have hp := product_price (X := fun _ => X) ha (fun _ => by omega)
    (by omega : 0 < r) (fun _ => within_box (m := m) (by omega)) hD (fun _ => hc _ hq)
    (fun _ => hx) (fun _ => hs)
  have he : boxWord x (fun _ => X) = slide m X := by
    funext σ
    rw [boxWord,Fin.prod_univ_one]
    rfl
  simpa only [he,Fin.prod_univ_one,pow_one] using hp

theorem slide_room (hn : Tendsto N l atTop)
    (hv : Tendsto (fun i => (v i:ℝ)/N i) l (𝓝 0)) (hc : 0 < c) :
    ∀ᶠ i in l, 2 ≤ ⌊c/8*N i⌋₊ ∧ |v i| + 4*⌊c/8*N i⌋₊ < (⌊c*N i⌋₊:ℤ) := by
  have hh := hv.abs.add ((radius_limit hn (by positivity : 0 < c/8)).const_mul 4)
  rw [abs_zero,zero_add] at hh
  filter_upwards [hn.eventually_gt_atTop 0,hh.eventually_lt (radius_limit hn hc) (by linarith),
    ((tendsto_nat_floor_mul_atTop _ (by positivity : 0 < c/8)).comp hn).eventually_ge_atTop 2]
    with i hh₀ hi hi'
  rw [abs_div,Nat.abs_cast,← mul_div_assoc,← add_div] at hi
  have hb := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hh₀)).mp hi
  exact ⟨hi',by exact_mod_cast hb⟩

theorem Source.slide (hy : Source l N Y) (hn : Tendsto N l atTop)
    (hv : Tendsto (fun i => (v i:ℝ)/N i) l (𝓝 0)) :
    Source l N (fun i => Heat.slide (v i) (Y i)) := by
  refine ⟨hy.positive.mono fun i hi _ => hi _,?_⟩
  intro c hc hu
  obtain ⟨B,hB,hb⟩ := hy.price (c/8) (by positivity) (by linarith)
  obtain ⟨D,hD,hd⟩ := slide_price
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [hb,slide_room hn hv hc] with i hi hh
  obtain ⟨⟨hm,b,hb⟩,hs,hp⟩ := hi
  refine ⟨⟨hm.comp (continuous_shift _).measurable,b,fun _ => hb _⟩,
    (shift_dependsOn hs _).mono (Finset.coe_subset.mpr (within_box (m := v i)
      (by have := hh.2; omega))),?_⟩
  exact (hd hh.1 hh.2 ⟨hm,b,hb⟩ hs).trans (mul_le_mul_of_nonneg_left hp hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
