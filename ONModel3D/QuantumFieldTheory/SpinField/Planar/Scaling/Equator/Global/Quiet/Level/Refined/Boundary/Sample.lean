module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A circle, and hence a finite union of circular boundaries, can
be covered by a number of small disks proportional to the reciprocal
of their common radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Set Metric
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

open Refined.Refinement (lift)
open Refined.Cell (grid strip anchor Fine)

variable {z : ι → ℂ} {s t : ℝ} {u v : ℂ} {D : ι → Set ℂ} {F : Set ℂ}

open Real (pi)
open Complex (arg I)
open scoped Real

def Short (F : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ K : Finset ℂ, Net F s K ∧ K.card * s ≤ C

private def sample (u : ℂ) (r : ℝ) (x : ℝ) : ℂ :=
  u + r * Complex.exp ((x-π)*I)

private theorem sample_close {r x y : ℝ} (hr : 0 < r) (h : |x-y| ≤ 1) :
    dist (sample u r x) (sample u r y) ≤ r * (2 * |x-y|) := by
  have he : (x-π:ℂ)*I = (y-π:ℂ)*I + ((x-y:ℝ):ℂ)*I := by push_cast; ring
  have hf : ‖((x-y:ℝ):ℂ)*I‖ = |x-y| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [sample,sample,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hr.le,he,Complex.exp_add,← mul_sub_one,norm_mul]
  have hj : ‖Complex.exp ((y-π:ℂ)*I)‖ = 1 := by
    rw [← Complex.ofReal_sub,Complex.norm_exp_ofReal_mul_I]
  rw [hj,one_mul]
  have hh := Complex.norm_exp_sub_one_le (hf.trans_le h)
  rw [hf] at hh
  exact mul_le_mul_of_nonneg_left hh hr.le

variable {r : ℝ}

theorem Short.circle (u : ℂ) (hr : 0 < r) : Short (sphere u r) := by
  classical
  refine ⟨2*π*(2*(r+1))+1,by positivity,?_⟩
  intro s hs hs'
  let a := s/(2*(r+1))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(r+1))).mpr (by linarith only [hr,hs'])
  have hs₀ : s = a * (2*(r+1)) := (div_mul_cancel₀ s (by positivity : 2*(r+1) ≠ 0)).symm
  let n := ⌊2*π/a⌋₊
  let K := (Finset.range (n+1)).image (fun k : ℕ => sample u r ((k:ℝ)*a))
  refine ⟨K,?_,?_⟩
  · intro v hv
    have hh : ‖v-u‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hv
    let b := arg (v-u)+π
    have hb : 0 ≤ b := by unfold b; linarith only [Complex.neg_pi_lt_arg (v-u)]
    have hb' : b ≤ 2*π := by unfold b; linarith only [Complex.arg_le_pi (v-u)]
    let k := ⌊b/a⌋₊
    have hk : k ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right hb' ha.le)
    have h₁ : (k:ℝ)*a ≤ b := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hb ha.le))
    have h₂ : b < ((k:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    have he : |b-k*a| ≤ a := abs_le.mpr
      ⟨by linarith only [ha,h₁],by linarith only [h₂]⟩
    have hf : sample u r b = v := by
      rw [sample,show (b:ℂ)-π = arg (v-u) by unfold b; push_cast; ring,
        ← hh,Complex.norm_mul_exp_arg_mul_I]
      ring
    refine ⟨_,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩,?_⟩
    exact (congrArg (fun z => dist z (sample u r ((k:ℝ)*a))) hf.symm).trans_le
      ((sample_close hr (he.trans ha')).trans
        (by linarith only [mul_le_mul_of_nonneg_left he hr.le,hs₀,ha]))
  have hn : (n:ℝ)*a ≤ 2*π := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hk : K.card ≤ n+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hks : (K.card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hk
  have hd : (n:ℝ)*s ≤ 2*π*(2*(r+1)) := by
    rw [hs₀,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hks hs.le,hd,hs']

theorem Short.union {A B : Set ℂ} (h : Short A) (k : Short B) : Short (A ∪ B) := by
  classical
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,add_pos hC hD,fun s hs hs' => ?_⟩
  obtain ⟨K,hk,hk'⟩ := h s hs hs'
  obtain ⟨L,hl,hl'⟩ := k s hs hs'
  refine ⟨K ∪ L,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨u,hu,hd⟩ := hk z hz
      exact ⟨u,Finset.mem_union.mpr (.inl hu),hd⟩
    obtain ⟨u,hu,hd⟩ := hl z hz
    exact ⟨u,Finset.mem_union.mpr (.inr hu),hd⟩
  have he : ((K ∪ L).card:ℝ) ≤ K.card + (L.card:ℝ) := by exact_mod_cast Finset.card_union_le K L
  linarith only [mul_le_mul_of_nonneg_right he hs.le,hk',hl']

theorem Short.of_circles (h : Transverse.Circles F) : Short F := by
  classical
  obtain ⟨K,hk,hF⟩ := h
  have he : Short (⋃ i ∈ K, sphere i.1 i.2) := by
    clear hF
    induction K using Finset.induction_on with
    | empty =>
      simp
      exact ⟨1,one_pos,fun _ _ _ => ⟨∅,fun _ hz => hz.elim,by simp⟩⟩
    | @insert i K _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (Short.circle _ (hk i (Finset.mem_insert_self ..))).union
        (ih (fun j hj => hk j (Finset.mem_insert_of_mem hj)))
  obtain ⟨C,hc,hh⟩ := he
  refine ⟨C,hc,fun s hs hs' => ?_⟩
  obtain ⟨U,hu,hk⟩ := hh s hs hs'
  exact ⟨U,fun z hz => hu z (hF hz),hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
