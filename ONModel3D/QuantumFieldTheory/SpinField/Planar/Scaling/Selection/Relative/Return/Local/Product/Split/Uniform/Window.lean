module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Far
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Tail

/-! The adjacent-window comparison and the initial far-group bound
are stable under uniform bounds on the moving input tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (moved moved_close moved_moderate moved_supported restrict)
open Meet.Restart.Layer (shiftMap)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Filter
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk}

theorem moved_group_increment_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) (x : I → ℕ → Site)
    (hx : ∀ n i, i ∈ J → ∀ j ∈ J, ‖x i n‖ ≤ (K₀:ℝ)*‖x j n‖)
    {B : Set (regular hk)} (hB : MomentBounded B)
    (f : ℕ → regular hk) (g : I → ℕ → regular hk) (d : ι →₀ ℕ)
    (hf : ∀ n, f n ∈ B) (hg : ∀ i ∈ J, ∀ n, g i n ∈ B) :
    let G (n : ℕ) := product e (J.map fun i => shiftMap hk hh (x i n) (g i n))
    Small (fun n =>
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ (n+1)) (cubes.box (n+1)))
        (f n) (G n) d -
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ n) (cubes.box n))
        (f n) (G n) d) := by
  intro G
  let k := slotCount K₀ d.degree
  let g' (i) (n) := shiftMap hk hh (x i n) (g i n)
  let g₀ (i) (n : ℕ) := shiftMap hk hh (x i n) (crop hk (Geometry.scale k n) (g i n))
  let F (n) := crop hk (Geometry.scale k n) (f n)
  let P (n : ℕ) := ∃ i ∈ J, ‖x i n‖ ≤ threshold r K₀ d.degree n
  obtain ⟨D,hD⟩ := Geometry.positive k
  have hg' (i : I) (hi : i ∈ J) : Moderate (g' i) :=
    moved_moderate_of_bounded hB (hg i hi) hh (x i)
  have hclose (i : I) (hi : i ∈ J) : Close (g' i) (g₀ i) :=
    (moved_close_of_bounded hB (hg i hi) hh (x i) (.of_forall hD)).symm
  have hF : Close F f := crop_close_of_bounded hB hf (.of_forall hD)
  refine grouped_increment he hh h₀ (earlySlots_card K₀ d.degree) (lateSlots_card K₀ d.degree)
    (fun _ => earlySlots_early) (fun _ => lateSlots_early) (moderate_of_bounded hB hf)
    (product_moderate e J g' hg') hF.symm
    (product_close J g' g₀ hg' hclose) P ?_ ?_ ?_
  · intro i _
    exact .of_forall fun n => (crop_supported hk _ _).mono (Cut.box_subset
      ((Geometry.ordered i n).1.trans (Recovery.Layer.Band.Tree.le_combine _ _)))
  · intro i hi
    filter_upwards [(Geometry.grows k).eventually (eventually_gt_atTop 0)] with n hn
    by_cases hn' : P n
    · obtain ⟨j,hj,hj'⟩ := hn'
      rw [restrict,ite_eq_left (show P n from ⟨j,hj,hj'⟩)]
      exact product_supported e _ (fun u hu => by
        obtain ⟨i',hi',rfl⟩ := List.mem_map.mp hu
        exact (moved_supported hk hh (x i' n) _ (g i' n)).mono
          (group_near hi hn ((hx n i' hi' j hj).trans (mul_le_mul_of_nonneg_left hj'
            (Nat.cast_nonneg K₀)))))
    · rw [restrict,ite_eq_right hn']
      exact Supported.zero hk _
  · intro i hi
    refine .of_forall fun n => ?_
    by_cases hn : P n
    · exact ⟨0,by rw [restrict,ite_eq_right (not_not.mpr hn)]; exact Supported.zero hk _⟩
    rw [restrict,ite_eq_left hn]
    apply product_shell
    intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have hfar : (threshold r K₀ d.degree n : ℝ) < ‖x j n‖ :=
      lt_of_not_ge fun hj' => hn ⟨j,hj,hj'⟩
    obtain ⟨N,hN⟩ := group_far hi hfar
    exact ⟨N,(moved_supported hk hh (x j n) _ (g j n)).mono hN⟩

set_option maxHeartbeats 600000 in
theorem finite_far_small_bounded (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) {B : Set (regular hk)} (hB : MomentBounded B)
    (f : ℕ → regular hk) (g : I → ℕ → regular hk) (d : ι →₀ ℕ)
    (hf : ∀ n, f n ∈ B) (hg : ∀ i ∈ J, ∀ n, g i n ∈ B) (x : ℕ → I → Site)
    (hx : ∀ᶠ n in atTop, ∀ i ∈ J, (threshold r K₀ d.degree n : ℝ) < ‖x n i‖) :
    Small (fun n => finiteCovariance e h₀ n (f n) (grouped e hh J (fun i => g i n) (x n)) d) := by
  let k := slotCount K₀ d.degree
  let g' (i) (n) := shiftMap hk hh (x n i) (g i n)
  let g₀ (i) (n : ℕ) := shiftMap hk hh (x n i) (crop hk (Geometry.scale k n) (g i n))
  let F (n) := crop hk (Geometry.scale k n) (f n)
  let G (n : ℕ) := product e (J.map fun i => g₀ i n)
  let u (n : ℕ) := grouped e hh J (fun i => g i n) (x n)
  obtain ⟨D,hD⟩ := Geometry.positive k
  have hg' (i : I) (hi : i ∈ J) : Moderate (g' i) :=
    moved_moderate_of_bounded hB (hg i hi) hh (fun n => x n i)
  have hclose (i : I) (hi : i ∈ J) : Close (g' i) (g₀ i) :=
    (moved_close_of_bounded hB (hg i hi) hh (fun n => x n i) (.of_forall hD)).symm
  have hF : Close F f := crop_close_of_bounded hB hf (.of_forall hD)
  have hm := moderate_of_bounded hB hf
  have hu : Moderate u := product_moderate e J g' hg'
  have hc : Close u G := product_close J g' g₀ hg' hclose
  have hG : Moderate G := hc.symm.moderate hu
  have hW (i) (hi : i ∈ earlySlots K₀ d.degree) : Away i G := by
    filter_upwards [hx] with n hn
    apply product_shell
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨N,hN⟩ := group_far hi (hn j hj)
    exact ⟨N,(moved_supported hk hh (x n j) _ (g j n)).mono hN⟩
  have hn (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  let s := Stage.plain ι hk id hn
  have hs := Variation.outside s he hh h₀ (d := d) (earlySlots_card K₀ d.degree)
    (fun _ => earlySlots_early) (hF.moderate hm)
    (fun i _ => .of_forall fun n => (crop_supported hk _ _).mono (Cut.box_subset
      ((Geometry.ordered i n).1.trans (Recovery.Layer.Band.Tree.le_combine _ _)))) hG hW
  have ht := Variation.trim s hh e h₀ k hm hu hF.symm hc d
  rw [Stage.plain_eq e h₀ _ hn] at ht
  unfold Close at ht
  have hsum := ht.add hs
  rw [sub_add_cancel,show s.window = cubes.box from rfl] at hsum
  change Small (fun n => finiteCovariance e h₀ n (f n) (grouped e hh J (fun i => g i n) (x n)) d) at hsum
  exact hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
