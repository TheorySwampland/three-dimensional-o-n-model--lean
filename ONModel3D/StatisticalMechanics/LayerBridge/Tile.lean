module

public import ONModel3D.StatisticalMechanics.LayerBridge.Face
import Mathlib.Tactic.Ring

/-! Exact partitions of a section into translates of a fixed square,
ising-ii/lateral.md, lines 46–55. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter LayerChain PhaseDiagram.Pressure

def radius (b m : ℕ) : ℕ := (2 * b + 1) * m + b

def centers (k : Fin 3) (b m : ℕ) : Finset Site :=
  (face k m).image fun x => (2 * b + 1) • x

theorem tendsto_radius (b : ℕ) : Tendsto (radius b) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m =>
    (Nat.le_mul_of_pos_left m (Nat.succ_pos (2*b))).trans (Nat.le_add_right _ b)) tendsto_id

theorem center_flat (k : Fin 3) (b m : ℕ) : ∀ x ∈ centers k b m, x k = 0 := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  rw [Pi.smul_apply, Prism.face_flat k m u hu, smul_zero]

theorem tile_subset (k : Fin 3) (b m : ℕ) {x : Site} (hx : x ∈ centers k b m) :
    move x (face k b) ⊆ face k (radius b m) := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  change x + v ∈ face k (radius b m)
  refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have hu' := abs_le.mpr ((box_mem_iff u m).mp (Finset.mem_filter.mp hu).1 i)
    have hv' := abs_le.mpr ((box_mem_iff v b).mp (Finset.mem_filter.mp hv).1 i)
    apply abs_le.mp
    rw [radius, Nat.cast_add, Nat.cast_mul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ hv')
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg _)
  · rw [Pi.add_apply, center_flat k b m x hx, Prism.face_flat k b v hv, zero_add]

theorem tile_disjoint (k : Fin 3) (b m : ℕ) :
    ∀ x ∈ centers k b m, ∀ y ∈ centers k b m, x ≠ y →
      Disjoint (move x (face k b)) (move y (face k b)) := by
  intro x hx y hy hxy
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨s, hs, h₁⟩ := Finset.mem_map.mp hz
  obtain ⟨t, ht, h₂⟩ := Finset.mem_map.mp hz'
  have he : (2*b+1) • u + s = (2*b+1) • v + t := h₁.trans h₂.symm
  apply hxy
  apply congrArg ((2*b+1) • ·)
  funext i
  by_contra hn
  have hsi := (box_mem_iff s b).mp (Finset.mem_filter.mp hs).1 i
  have hti := (box_mem_iff t b).mp (Finset.mem_filter.mp ht).1 i
  have hei := congrFun he i
  simp only [Pi.add_apply, Pi.smul_apply] at hei
  simp only [nsmul_eq_mul] at hei
  have hdiff : ((2*b+1 : ℕ) : ℤ) * (u i - v i) = t i - s i := by rw [mul_sub]; omega
  have hgap : ((2*b+1 : ℕ) : ℤ) ≤ |t i - s i| := by
    rw [← hdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (sub_ne_zero.mpr hn))
  have hnear : |t i - s i| ≤ 2 * (b : ℤ) := abs_le.mpr (by omega)
  omega

theorem area_tile (k : Fin 3) (b m : ℕ) :
    (face k (radius b m)).card = (centers k b m).card * (face k b).card := by
  have hi : Function.Injective (fun x : Site => (2*b+1) • x) :=
    nsmul_right_injective (Nat.succ_ne_zero _)
  rw [centers, Finset.card_image_of_injective _ hi, face_card, face_card, face_card, radius]
  ring

theorem tile_cover (k : Fin 3) (b m : ℕ) :
    (centers k b m).biUnion (fun x => move x (face k b)) = face k (radius b m) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
    exact tile_subset k b m hx hxy
  · rw [Finset.card_biUnion (fun x hx y hy hxy => tile_disjoint k b m x hx y hy hxy),
      area_tile]
    simp only [move, Finset.card_map, Finset.sum_const, smul_eq_mul, le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
