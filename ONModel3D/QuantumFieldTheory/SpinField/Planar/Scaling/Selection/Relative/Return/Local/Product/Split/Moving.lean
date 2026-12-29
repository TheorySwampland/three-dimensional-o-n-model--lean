module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Geometry

/-! A family of moving centers with comparable distances can be tested
as one remote group. Adjacent finite coefficient errors decay with
every polynomial weight, uniformly along such a moving configuration. -/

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

private theorem product_close {I : Type*} (J : List I) (f g : I → ℕ → regular hk)
    (hf : ∀ i ∈ J, Moderate (f i)) (hfg : ∀ i ∈ J, Close (f i) (g i)) :
    Close (fun n => product e (J.map fun i => f i n))
      (fun n => product e (J.map fun i => g i n)) := by
  induction J with
  | nil => exact Close.refl _
  | cons i J ih =>
    exact (hfg i (List.mem_cons_self ..)).product (ih
      (fun j hj => hf j (List.mem_cons_of_mem i hj))
      (fun j hj => hfg j (List.mem_cons_of_mem i hj)))
      (hf i (List.mem_cons_self ..))
      (product_moderate e J f (fun j hj => hf j (List.mem_cons_of_mem i hj)))

private theorem product_shell (J : List (regular hk)) (V : Finset Site)
    (hJ : ∀ u ∈ J, ∃ N, Supported (box N \ V) u) :
    ∃ N, Supported (box N \ V) (product e J) := by
  induction J with
  | nil => exact ⟨0,Supported.one e _⟩
  | cons u J ih =>
    obtain ⟨N,hN⟩ := hJ u (List.mem_cons_self ..)
    obtain ⟨M,hM⟩ := ih fun w hw => hJ w (List.mem_cons_of_mem u hw)
    refine ⟨max N M,?_⟩
    exact (hN.mono (Finset.sdiff_subset_sdiff (Cut.box_subset (le_max_left _ _)) le_rfl)).times
      (hM.mono (Finset.sdiff_subset_sdiff (Cut.box_subset (le_max_right _ _)) le_rfl))

theorem moved_group_increment (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (K₀ : ℕ) {I : Type*} (J : List I) (x : I → ℕ → Site)
    (hx : ∀ n i, i ∈ J → ∀ j ∈ J, ‖x i n‖ ≤ (K₀:ℝ)*‖x j n‖)
    (f : regular hk) (g : I → regular hk) (d : ι →₀ ℕ) :
    let G (n : ℕ) := product e (J.map fun i => shiftMap hk hh (x i n) (g i))
    Small (fun n =>
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ (n+1)) (cubes.box (n+1)))
        f (G n) d -
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ n) (cubes.box n))
        f (G n) d) := by
  intro G
  let k := slotCount K₀ d.degree
  let g' (i) := moved hk hh (x i) (g i)
  let g₀ (i) (n : ℕ) := shiftMap hk hh (x i n) (crop hk (Geometry.scale k n) (g i))
  let F := center hk k f
  let P (n : ℕ) := ∃ i ∈ J, ‖x i n‖ ≤ threshold r K₀ d.degree n
  have hg' (i : I) : Moderate (g' i) := moved_moderate hk hh (x i) (g i)
  have hclose (i : I) : Close (g' i) (g₀ i) := by
    obtain ⟨D,hD⟩ := Geometry.positive k
    exact (moved_close hk hh (x i) (g i) (.of_forall hD)).symm
  refine grouped_increment he hh h₀ (earlySlots_card K₀ d.degree) (lateSlots_card K₀ d.degree)
    (fun _ => earlySlots_early) (fun _ => lateSlots_early) (Moderate.const f)
    (product_moderate e J g' (fun i _ => hg' i)) (center_close hk k f).symm
    (product_close J g' g₀ (fun i _ => hg' i) (fun i _ => hclose i)) P
    (fun i _ => center_inside hk i f) ?_ ?_
  · intro i hi
    filter_upwards [(Geometry.grows k).eventually (eventually_gt_atTop 0)] with n hn
    by_cases hn' : P n
    · obtain ⟨j,hj,hj'⟩ := hn'
      rw [restrict,ite_eq_left (show P n from ⟨j,hj,hj'⟩)]
      exact product_supported e _ (fun u hu => by
        obtain ⟨i',hi',rfl⟩ := List.mem_map.mp hu
        exact (moved_supported hk hh (x i' n) _ (g i')).mono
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
    exact ⟨N,(moved_supported hk hh (x j n) _ (g j)).mono hN⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
