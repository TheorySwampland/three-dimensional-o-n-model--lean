module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Count the ordinary visits on each path before averaging the
clock. The same deterministic argument applies to every free graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit

open StatisticalMechanics Finset MeasureTheory
open Equator.Window.Bridge (in_cube in_ball)
open Equator.Window.Bridge.Mesh (positions visited law_support)
open NonGaussian.Bridge (History freeGraph ordinary ordinary_first ordinary_last_step freeGraph_jump)
open NonGaussian.Relative (Clock)
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget.Geometry (cell corner belt cell_dist cell_cover)
open Equator.Window.Bridge.Transit (levels sweep near centers weight laplace touches
  weight_integrable measurable_touches weight_pos)
open Record.Contact (around around_mem)

variable {c : Site} {R s : ℕ} {D Λ : Finset Site} {a b : ↥Λ} {u : List ↥Λ}
  {β : ℝ} {hβ : 0 ≤ β}

local notation "G" => freeGraph hβ Λ

theorem intermediate (hw : ordinary G 1 a b u ≠ 0) {x : ℝ}
    (ha : dist a.val c ≤ x) (hb : x < dist b.val c) :
    ∃ y ∈ u, x < dist y.val c ∧ dist y.val c ≤ x+1 := by
  obtain ⟨p,j,v,rfl,hj,hp,_⟩ := (ordinary_first G 1 (hit := fun y => x < dist y.val c) hw hb).split
  obtain ⟨i,hi,he⟩ := ordinary_last_step (show a ≠ j from fun h => hj.not_ge (h ▸ ha)) hw
  have hd : dist j.val i.val = 1 := by
    rw [dist_eq_norm]
    obtain ⟨k,hk|hk⟩ := freeGraph_jump hβ Λ he
    · rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one]
    rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one]
  refine ⟨j,by simp,hj,?_⟩
  have h := dist_triangle j.val i.val c
  rw [hd] at h
  exact h.trans ((add_le_add le_rfl (le_of_not_gt (hp i hi))).trans_eq (add_comm ..))

theorem sampled (g : Gap c R D) (hs : 1 ≤ s) (hw : ordinary G 1 a b u ≠ 0)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high) (j : ℕ) (hj : j < levels g s) :
    ∃ y ∈ u, y.val ∈ sweep g ∧
      (g.a + 3*g.width/8)*R + 3*s*j < dist y.val c ∧
      dist y.val c ≤ (g.a + 3*g.width/8)*R + 3*s*j + 1 := by
  have hr : 0 ≤ g.width*R := mul_nonneg g.width_pos.le (Nat.cast_nonneg _)
  have hs' : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr hs
  have hj' : ((j:ℝ)+1)*(16*s) ≤ g.width*R := by
    rw [← le_div_iff₀ (by positivity),← Nat.cast_succ]
    exact (Nat.le_floor_iff (by positivity)).mp hj
  obtain ⟨ha',hb'⟩ := positions g ha hb
  have h0 : 0 ≤ 3*(s:ℝ)*j := by positivity
  obtain ⟨y,hy,hl,hu⟩ := intermediate hw (c := c)
    (x := (g.a + 3*g.width/8)*R + 3*s*j) (by linarith only [ha',hr,h0])
    (by unfold Gap.width at hj' hb' ⊢; linarith only [hj',hb',hs',h0])
  refine ⟨y,hy,mem_sdiff.mpr ⟨?_,?_⟩,hl,hu⟩
  · rw [in_ball (by unfold Gap.width; linarith only [g.one,g.lt] :
        0 ≤ g.b-3*g.width/8)]
    unfold Gap.width at hu hj' ⊢
    linarith only [hu,hj',hs',h0]
  rw [in_ball (by linarith only [g.one,g.width_pos] : 0 ≤ g.a+3*g.width/8)]
  linarith only [hl,h0]

theorem many (g : Gap c R D) (hs : 1 ≤ s) (hw : ordinary G 1 a b u ≠ 0)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high) :
    levels g s ≤ (near g s u.toFinset).card := by
  let : Nonempty ↥Λ := ⟨a⟩
  choose! p hp hp' hl hu using sampled g hs hw ha hb
  have hi (j : ℕ) (hj : j ∈ range (levels g s)) :
      cell s (p j).val ∈ near g s u.toFinset := by
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hp' _ hj'),p j,List.mem_toFinset.mpr (hp _ hj'),?_⟩
    rw [around_mem,← dist_eq_norm]
    exact in_cube.mp (cell_cover hs _)
  have hn (j k : ℕ) (hj : j < levels g s) (hk : k < levels g s)
      (he : cell s (p j).val = cell s (p k).val) : k ≤ j := by
    by_contra! hh
    have hd := (dist_triangle (p k).val (p j).val c).trans
      (add_le_add (cell_dist hs he.symm) (hu j hj))
    have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast hh
    have hu' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 3*(s:ℝ))
    linarith only [hd,hl k hk,hu',show 1 ≤ (s:ℝ) from Nat.one_le_cast.mpr hs]
  rw [← card_range (levels g s)]
  exact card_le_card_of_injOn (fun j => cell s (p j).val) hi fun j hj k hk he =>
    le_antisymm (hn k j (mem_range.mp hk) (mem_range.mp hj) he.symm)
      (hn j k (mem_range.mp hj) (mem_range.mp hk) he)

local notation "μ" => NonGaussian.Bridge.Occupation.law G a b

theorem many_ae (g : Gap c R D) (hs : 1 ≤ s)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high) :
    ∀ᵐ h ∂μ, levels g s ≤ (near g s (visited (h 0))).card := by
  let S := {u : Finset ↥Λ | ¬levels g s ≤ (near g s u).card}
  rw [ae_iff]
  refine (law_support G a b S).symm.trans ?_
  refine tsum_eq_zero_iff.mpr fun w => ?_
  by_cases hw : NonGaussian.Bridge.ordinary G 1 a b w = 0
  · exact Set.indicator_apply_eq_zero.mpr (fun _ => hw)
  exact Set.indicator_of_notMem (s := {w : List ↥Λ | w.toFinset ∈ S})
    (a := w) (fun h => h (many g hs hw ha hb)) _

theorem count_laplace (g : Gap c R D) (hs : 1 ≤ s)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high)
    (F : Clock (History ↥Λ)) {t : ℝ} (ht : 0 ≤ t) :
    (levels g s:ℝ) * laplace μ F (belt g) t ≤
      ∑ z ∈ centers g s, ∫ h in touches (around (corner s z) s), Equator.Window.Bridge.Transit.weight F (belt g) t h ∂μ := by
  let W := Equator.Window.Bridge.Transit.weight F (belt g) t
  let T := fun z => touches (Λ := Λ) (around (corner s z) s)
  have hi := weight_integrable μ F (belt g) ht
  have hm (z) (_ : z ∈ centers g s) : Integrable ((T z).indicator W) μ :=
    hi.indicator (measurable_touches _)
  unfold laplace
  simp_rw [← integral_indicator (measurable_touches _)]
  rw [← integral_finsetSum _ hm,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) (integrable_finsetSum _ hm) ?_
  filter_upwards [many_ae (hβ := hβ) g hs ha hb] with h hh
  have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : (levels g s:ℝ) ≤ _)
    (weight_pos F (belt g) t h).le
  refine hp.trans_eq ?_
  unfold near
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ i ∈ visited (h 0), i.val ∈ around (corner s z) s
  · rw [ite_eq_left hz,Set.indicator_of_mem (show h ∈ T z from hz)]
  rw [ite_eq_right hz,Set.indicator_of_notMem (show h ∉ T z from hz)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
