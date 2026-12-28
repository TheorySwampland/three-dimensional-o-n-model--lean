module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A spatial crossing has a visit at each intermediate radius up
to a single lattice step. Sampling radii three cell widths apart
gives a deterministic lower bound for the number of cells hit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open StatisticalMechanics Finset MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary ordinary_first ordinary_last_step freeGraph_jump)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (cell corner belt cell_dist cell_cover)
open Record.Contact (around around_mem)
open scoped ENNReal

variable {c : Site} {R s : ℕ} {D Λ : Finset Site} {a b : ↥Λ} {u : List ↥Λ}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem intermediate (hw : ordinary G 1 a b u ≠ 0) {x : ℝ}
    (ha : dist a.val c ≤ x) (hb : x < dist b.val c) :
    ∃ y ∈ u, x < dist y.val c ∧ dist y.val c ≤ x+1 := by
  obtain ⟨p,j,v,rfl,hj,hp,_⟩ := (ordinary_first G 1 (hit := fun y => x < dist y.val c) hw hb).split
  obtain ⟨i,hi,he⟩ := ordinary_last_step (show a ≠ j from fun h => hj.not_ge (h ▸ ha)) hw
  have hd : dist j.val i.val = 1 := by
    rw [dist_eq_norm]
    obtain ⟨k,hk|hk⟩ := freeGraph_jump betaChi_pos.le Λ he
    · rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one]
    rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one]
  refine ⟨j,by simp,hj,?_⟩
  have h := dist_triangle j.val i.val c
  rw [hd] at h
  exact h.trans ((add_le_add le_rfl (le_of_not_gt (hp i hi))).trans_eq (add_comm ..))

def sweep (g : Gap c R D) := ball c R (g.b-3*g.width/8) \ ball c R (g.a+3*g.width/8)

def centers (g : Gap c R D) (s : ℕ) := (sweep g).image (cell s)

def levels (g : Gap c R D) (s : ℕ) : ℕ := ⌊g.width * R / (16 * s)⌋₊

def near (g : Gap c R D) (s : ℕ) {Λ : Finset Site} (S : Finset ↥Λ) :=
  (centers g s).filter (fun z => ∃ i ∈ S, i.val ∈ around (corner s z) s)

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
  obtain ⟨ha',hb'⟩ := Mesh.positions g ha hb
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
