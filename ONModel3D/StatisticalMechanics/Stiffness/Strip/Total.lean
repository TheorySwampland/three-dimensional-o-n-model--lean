module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Inside
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Tile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square sum over the retained sites of a slab, summed over all tiles, for a single
environment. The energies of all tiles are paid by the energy on one shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Retain (HasReach obstacle kept agent)
open Stiffness.Geometry (cube mem_cube bondsIn mem_bondsIn slab Tame traceConst slope)
open scoped Classical

variable {N : ℕ+} {β C t T Λ m ε : ℝ} {E : Axes N} {n : ℕ} {η : SpinConfiguration N}
  {V : Site → SpinConfiguration N → ℝ}

/-- The factor of the energy in the estimate over all tiles. -/
def toll (β C t T Λ : ℝ) (n R b : ℕ) : ℝ :=
  2 * (2 * (3 * C * (20 + t⁻¹ ^ 2)) * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3)) *
      (729 * (2 * Span.reach n + 1) ^ 3) +
    Λ / R * (729 * (3 * rowConst * (2 * β * t ^ 2)⁻¹))

theorem halo_sub {R b : ℕ} (hb : b ≤ R) {z y : Site} (hy : y ∈ halo R b z) :
    ∀ j, |y j - R * z j| ≤ 2 * R := fun j => by
  obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
  have h1 := mem_cube.mp hx j
  have h2 := abs_le.mp (Geometry.mem_move_box.mp hyx j)
  have h3 : (b:ℤ) ≤ R := by exact_mod_cast hb
  change (R:ℤ) * z j ≤ x j ∧ x j < (R:ℤ) * z j + R at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The energy near a site as a sum over the bonds of its window. -/
theorem energyAt_eq (β : ℝ) (E : Axes N) (n : ℕ) (V : Site → SpinConfiguration N → ℝ) (y : Site)
    (η : SpinConfiguration N) : Span.energyAt β E n y (fun x => V x η) η =
      ∑ f ∈ bondsIn (move y (box (Span.reach n))), rise β E V f η :=
  Finset.sum_congr rfl fun _ _ => rfl

theorem conductance_mul_eq (β : ℝ) (E : Axes N) (V : Site → SpinConfiguration N → ℝ)
    (f : LatticeBond) (η : SpinConfiguration N) :
    Retain.conductance β E η f * (V (target f) η - V f.1 η) ^ 2 = rise β E V f η := rfl

/-- The energies near the halos of all tiles. -/
theorem halo_energy (hβ : 0 ≤ β) {R b : ℕ} (hR : 1 ≤ R) (hb : b ≤ R) (S : Finset Site)
    {Φ : Finset LatticeBond}
    (hΦ : ∀ z ∈ S, ∀ y ∈ halo R b z, bondsIn (move y (box (Span.reach n))) ⊆ Φ) :
    ∑ z ∈ S, ∑ y ∈ halo R b z, Span.energyAt β E n y (fun x => V x η) η ≤
      729 * (2 * Span.reach n + 1) ^ 3 * ∑ f ∈ Φ, rise β E V f η := by
  have hr (f) := rise_nonneg (E := E) hβ V f η
  let W (y : Site) := bondsIn (move y (box (Span.reach n)))
  let g (f : LatticeBond) := rise β E V f η
  simp only [energyAt_eq]
  change ∑ z ∈ S, ∑ y ∈ halo R b z, ∑ f ∈ W y, g f ≤ _ * ∑ f ∈ Φ, g f
  have h1 := sum_cover_le S (fun z => halo R b z) (U := S.biUnion fun z => halo R b z)
    (fun z hz => Finset.subset_biUnion_of_mem (fun z => halo R b z) hz)
    (f := fun y => ∑ f ∈ W y, g f) (fun y => Finset.sum_nonneg fun f _ => hr f)
    (K := 729) fun y I₀ hI => tile_count I₀ hR y fun z hz => halo_sub hb (hI z hz)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine sum_cover_le (S.biUnion fun z => halo R b z) W (U := Φ) (fun y hy => ?_) (f := g) hr (K := (2 * Span.reach n + 1) ^ 3) fun f I₀ hI => ?_
  · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hy
    exact hΦ z hz y hyz
  · exact ball_count I₀ (Span.reach n) f.1 fun y hy => (mem_bondsIn.mp (hI y hy)).1

/-- The gradients at the representatives in all tiles. -/
theorem moved_energy (hβ : 0 < β) (ht : 0 < t) (hr : IsReady β C t E n η) {R b : ℕ} (hR : 1 ≤ R)
    (S : Finset Site) (hw : ∀ z ∈ S, ∀ e ∈ bondsIn (tile R z), Retain.weight (obstacle β E t η η) e ≤ b)
    {Φ : Finset LatticeBond} (hΦ : ∀ z ∈ S, ∀ x ∈ tile R z, ∀ f : LatticeBond,
      f.1 ∈ move x (box (b + 2)) → f ∈ Φ) :
    ∑ z ∈ S, ∑ e ∈ bondsIn (tile R z), slope (moved β E t η fun x => V x η) e ^ 2 /
        Retain.weight (obstacle β E t η η) e ^ 2 ≤
      729 * (3 * rowConst * (2 * β * t ^ 2)⁻¹) * ∑ f ∈ Φ, rise β E V f η := by
  let D := obstacle β E t η η
  let F := S.biUnion fun z => bondsIn (tile R z)
  have h1 := sum_cover_le S (fun z => bondsIn (tile R z)) (U := F)
    (fun z hz => Finset.subset_biUnion_of_mem (fun z => bondsIn (tile R z)) hz)
    (f := fun e => slope (moved β E t η fun x => V x η) e ^ 2 / Retain.weight D e ^ 2)
    (fun e => div_nonneg (sq_nonneg _) (sq_nonneg _)) (K := 729) fun e I₀ hI => tile_count I₀ hR e.1 fun z hz j => by
      have h2 := mem_cube.mp (mem_bondsIn.mp (hI z hz)).1 j
      change (R:ℤ) * z j ≤ e.1 j ∧ e.1 j < (R:ℤ) * z j + R at h2
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h3 := detour_local (E := E) (η := η) (b := b) (F := F) hβ ht hr.tame hr.reach (fun e he => by
    obtain ⟨z, hz, hez⟩ := Finset.mem_biUnion.mp he
    exact hw z hz e hez) fun x => V x η
  simp only [conductance_mul_eq] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) (h3.trans ?_)
  · simp only [Geometry.slope, sq_abs]
    rfl
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_)
      fun f _ _ => rise_nonneg hβ.le V f η) (mul_nonneg (mul_nonneg (by norm_num) rowConst_nonneg)
        (by positivity))
    obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨z, hz, hez⟩ := Finset.mem_biUnion.mp he
    exact hΦ z hz e.1 (mem_bondsIn.mp hez).1 f (Finset.mem_product.mp hfe).1

/-- All tiles which meet a set X of sites near a plane. -/
theorem tiles_le (hβ : 0 < β) (hC : 0 ≤ C) (ht : 0 < t) (hT : 0 ≤ T) (hm : 0 < m) (hε : 0 ≤ ε)
    (hΛ : 0 < Λ) (hr : IsReady β C t E n η) {R b : ℕ} (hb : 1 ≤ b) (hbR : b + 2 ≤ R)
    (hn : Span.reach n ≤ R) (q : ℕ) {X Ω : Finset Site} {Φ : Finset LatticeBond} {i : Fin 3} {s : ℝ}
    (hX : ∀ x ∈ X, |(x i : ℝ) - s| ≤ ε * R) (hΩ : ∀ x ∈ X, ∀ y, dist x y ≤ 4 * R → y ∈ Ω)
    (hΦ : ∀ x ∈ X, ∀ f : LatticeBond, dist x f.1 ≤ 4 * R → f ∈ Φ)
    (hf : Fair β E t m R b Ω (X.image (tileOf R)) (fun x => V x η) η) :
    (∑ x ∈ X, if x ∈ kept β E t η then V x η ^ 2 else 0) / (R:ℝ) ^ 3 ≤
      traceConst (3/2) (m / 2) * (ε + 1 / R) *
        (2 * ∑ z ∈ X.image (tileOf R),
            ((∑ x ∈ tile R z, height β 0 (amplitude E.p η) x * V x η) / (R:ℝ) ^ 3) ^ 2 +
          toll β C t T Λ n R b * ∑ f ∈ Φ, rise β E V f η +
          16 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 *
            ∑ z ∈ X.image (tileOf R), crowd β E n T (halo R b z) η ^ 2) +
      ∑ z ∈ X.image (tileOf R), (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R),
        moved β E t η (fun x => V x η) x ^ 2) / (R:ℝ) ^ 3 * (burden β E t R z η / Λ ^ 3) ^ q := by
  have hR : 1 ≤ R := by omega
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hbR' : (b:ℝ) + 2 ≤ R := by exact_mod_cast hbR
  have hnR : (Span.reach n : ℝ) ≤ R := by exact_mod_cast hn
  let S := X.image (tileOf R)
  let u (x : Site) := V x η
  let v := moved β E t η u
  -- sites of the tiles are near X
  have hnear (z) (hz : z ∈ S) (y) (hy : y ∈ tile R z) : ∃ x ∈ X, dist x y ≤ R := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx, dist_tile (mem_tileOf hR x) hy⟩
  have hin (z) (hz : z ∈ S) (y) (hy : y ∈ tile R z) : y ∈ Ω := by
    obtain ⟨x, hx, h⟩ := hnear z hz y hy
    exact hΩ x hx y (by linarith)
  have hτ : 0 ≤ traceConst (3/2) (m / 2) := by
    have hS := Geometry.sobolevConst_pos (p := 3/2) (by norm_num) (by norm_num)
    unfold traceConst
    positivity
  -- the retained sites
  have k1 : ∑ x ∈ X, (if x ∈ kept β E t η then V x η ^ 2 else 0) ≤
      ∑ z ∈ S, ∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), v x ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := tileOf R) (t := S) fun x hx =>
      Finset.mem_image_of_mem _ hx]
    refine Finset.sum_le_sum fun z _ => ?_
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => ?_) fun x _ _ => sq_nonneg (v x))
    · split_ifs with h
      · have e : v x = V x η := congrArg u (Retain.agent_retained h)
        rw [e]
      · exact sq_nonneg _
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨?_, hX x h1⟩
      rw [← h2]
      exact mem_tileOf hR x
  have k2 (z) (hz : z ∈ S) := tile_le (ε := ε) (T := T) (Λ := Λ) hβ.le hC ht hT hm hε hΛ hr hR hb
    q (z := z) (u := u) (fun x hx => hf.near x (hin z hz x hx)) (fun x hx => ⟨hf.small x (hin z hz x hx), by
      have h1 := hf.near x (hin z hz x hx)
      obtain ⟨x₀, hx₀, h2⟩ := hnear z hz x hx
      refine hf.small _ (hΩ x₀ hx₀ _ ?_)
      have h3 := Scalar.mem_cell_iff.mp h1
      rw [dist_comm] at h3
      linarith [dist_triangle x₀ x (agent (obstacle β E t η η) x)]⟩) (hf.level z hz).le i s
  refine (div_le_div_of_nonneg_right k1 (by positivity)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum k2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ (by positivity))) le_rfl
  have k3 := halo_energy (V := V) (E := E) (η := η) (n := n) hβ.le hR (by omega : b ≤ R) S (Φ := Φ)
    fun z hz y hy f hfy => by
      obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨x₀, hx₀, h2⟩ := hnear z hz x hx
      refine hΦ x₀ hx₀ f ?_
      have h3 := Scalar.mem_cell_iff.mp hyx
      have h4 := Scalar.mem_cell_iff.mp (mem_bondsIn.mp hfy).1
      rw [dist_comm] at h3 h4
      linarith [dist_triangle x₀ x f.1, dist_triangle x y f.1]
  have k4 := moved_energy (V := V) (E := E) (η := η) hβ ht hr hR S (b := b) (Φ := Φ)
    (fun z hz e he => hf.light e.1 (hin z hz e.1 (mem_bondsIn.mp he).1) e.2) fun z hz x hx f hfx => by
      obtain ⟨x₀, hx₀, h2⟩ := hnear z hz x hx
      refine hΦ x₀ hx₀ f ?_
      have h3 := Scalar.mem_cell_iff.mp hfx
      rw [dist_comm] at h3
      push_cast at h3
      linarith [dist_triangle x₀ x f.1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let κ := 2 * (3 * C * (20 + t⁻¹ ^ 2)) * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3)
  have hκ : 0 ≤ κ := by positivity
  have k5 := mul_le_mul_of_nonneg_left k3 hκ
  have k6 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ Λ / R)
  have e1 : toll β C t T Λ n R b * ∑ f ∈ Φ, rise β E V f η =
      2 * (κ * (729 * (2 * Span.reach n + 1) ^ 3 * ∑ f ∈ Φ, rise β E V f η)) +
        Λ / R * (729 * (3 * rowConst * (2 * β * t ^ 2)⁻¹) * ∑ f ∈ Φ, rise β E V f η) := by
    simp only [toll, κ]
    ring
  rw [e1]
  have e2 : 16 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 *
      ∑ z ∈ S, crowd β E n T (halo R b z) η ^ 2 = 2 * (8 * (b:ℝ) ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 *
        ∑ z ∈ S, crowd β E n T (halo R b z) η ^ 2) := by ring
  rw [e2]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
