module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Width.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one integer base mesh for all widths of the strip.
For this fixed spacing, every sufficiently large box contains
the complete neighbourhood on which the estimate is tested. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width

open Filter Finset Real StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (place layer)
open Loop.Time.Light.Plane (samplePoint)
open Window.Bridge (displacement)
open Lift (picks)
open Slit (mesh mesh_next)
open Strong (zone_disjoint zone_layer mem_zone)

variable {k l n w : ℕ} {Z P Q B : Set ℂ} {s : ℝ}

theorem base {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∃ w : ℕ, 0 < w ∧
      exp (-s) * (128*w) ≤ δ ∧ δ ≤ exp (-s) * (256*w) := by
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
    (show 0 < δ/128 by positivity)] with s hs
  let a := δ/(128*exp (-s))
  have hp : 0 < 128*exp (-s) := by positivity
  have ha : 1 ≤ a := (le_div_iff₀ hp).mpr (by linarith only [hs])
  have hw : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)
  have hw' : 1 ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast hw
  have ht : a ≤ 2*(⌊a⌋₊:ℝ) := by linarith only [hw',Nat.lt_floor_add_one a]
  refine ⟨⌊a⌋₊,hw,?_,?_⟩
  · linarith only [(le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans ha))]
  linarith only [(div_le_iff₀ hp).mp ht]

variable (g : Strip k l P Q B) (s : ℝ)

theorem buffer : ∀ᶠ n : ℕ in atTop, ∀ i ∈ picks s n P,
    ∀ y, dist y (place i) ≤ 21*width g s i → y ∈ box n := by
  have hs := exp_pos (-s)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((g.K + 2^l * g.δ)/exp (-s)))] with n hn i hi y hy
  have hx : point s i ∈ P := (mem_zone.mp hi).2
  have hb := g.bounded _ hx
  rw [point,samplePoint,norm_smul,Real.norm_of_nonneg hs.le] at hb
  have hp := (mul_le_mul_of_nonneg_left (Strong.place_le i) hs.le).trans hb
  have hw := g.high _ hx
  have hw' := g.pos.trans_le (g.low _ hx)
  have hdist := (dist_triangle y (place i) 0).trans (add_le_add hy le_rfl)
  rw [dist_zero_right,dist_zero_right] at hdist
  rw [PhaseDiagram.Decay.Radial.mem_box_iff,← Nat.cast_le (α := ℝ)]
  have he := displacement y 0
  rw [sub_zero,dist_zero_right] at he
  rw [he]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left hdist hs.le,hp,hw,hw',scale g s i,
    (div_le_iff₀ hs).mp hn]

theorem sizes (hw : 0 < w) (ha : exp (-s) * (128*w) ≤ g.δ)
    (hb : g.δ ≤ exp (-s) * (256*w)) :
    ∀ᶠ n : ℕ in atTop, Collar.Sizes n (512*k) l w (picks s n P) (width g s) := by
  filter_upwards [buffer g s] with n hn
  refine ⟨hw,?_,?_,hn,?_⟩
  · intro i hi
    apply le_of_mul_le_mul_left _ (exp_pos (-s))
    rw [scale]
    exact ha.trans (g.low _ (mem_zone.mp hi).2)
  · intro i hi
    have h := (g.high (point s i) (mem_zone.mp hi).2).trans_le
      (mul_le_mul_of_nonneg_left hb (by positivity))
    apply lt_of_mul_lt_mul_left _ (exp_pos (-s)).le
    unfold mesh
    push_cast
    linarith only [h,scale g s i]
  intro j _
  rw [mesh_next]
  push_cast
  exact cover g s (mesh w j)

include g in
theorem restrict (hZ : Z ⊆ B) (hp : Disjoint P Z) (hq : Disjoint Q Z) :
    ∀ᶠ u : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Collar.Covered n (512*k) l (picks u n Z)
      (picks u n P) (picks u n Q) (picks u n B) := by
  filter_upwards [base g.pos] with u hu
  obtain ⟨w,hw,ha,hb⟩ := hu
  filter_upwards [sizes g u hw ha hb] with n hn
  refine ⟨zone_layer ..,?_,subset_sdiff.mpr ⟨zone_layer ..,zone_disjoint _ _ _ hp⟩,
    subset_sdiff.mpr ⟨zone_layer ..,zone_disjoint _ _ _ hq⟩,w,width g u,hn,?_,?_⟩
  · intro i hi
    exact mem_zone.mpr ⟨(mem_zone.mp hi).1,hZ (mem_zone.mp hi).2⟩
  · intro i hi j hj
    have h := (g.apart (point u i) (mem_zone.mp hi).2 (point u j) (mem_zone.mp hj).2).trans (upper u i j)
    apply le_of_mul_le_mul_left _ (exp_pos (-u))
    linarith only [h,scale g u i]
  intro i hi j hj he
  refine mem_zone.mpr ⟨hj,g.room (point u i) (mem_zone.mp hi).2 (point u j) ((upper u j i).trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-u)).le,scale g u i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width
