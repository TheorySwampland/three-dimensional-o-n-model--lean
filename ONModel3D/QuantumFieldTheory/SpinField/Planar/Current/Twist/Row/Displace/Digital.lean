module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region

/-! A half-open cell of the ordinary height partition. The chart
may use coordinates on a quotient graph. Only its restriction to
the cell has to be one-to-one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Height (tile tile_iff center center_congr point enlarged)
open NonGaussian.Height.Wave (abs_coord_le)
open NonGaussian.Height.Local (corner mem_block block_in)
open NonGaussian.Bridge.Prediction (region region_mono)
open NonGaussian

variable {I : Type}
  (loc : I → Site) (P : Site → I) (T : Finset I) (n : ℕ) (x : Site)

structure Whole : Prop where
  exact : ∀ i, i ∈ T ↔ tile n (loc i) = tile n x
  left : ∀ i ∈ T, P (loc i) = i
  right : ∀ y, tile n y = tile n x → loc (P y) = y

def cell := T.filter (fun i => tile n (loc i) = tile n x)

variable {loc P T n x} {m : ℕ} {y : Site}

theorem quarter (h : ‖point y - center n x‖ ≤ ((2^n:ℕ):ℝ)/4) :
    tile n y = tile n x := by
  refine tile_iff.mpr fun i => ?_
  have hi := abs_le.mp ((abs_coord_le _ i).trans h)
  rw [Nat.cast_pow,Nat.cast_two] at hi
  change -((2:ℝ)^n/4) ≤ (y i:ℝ)-((tile n x i:ℝ)+1/2)*2^n ∧
    (y i:ℝ)-((tile n x i:ℝ)+1/2)*2^n ≤ (2:ℝ)^n/4 at hi
  have he : (tile n x i:ℝ)*2^n ≤ (y i:ℝ) ∧
      (y i:ℝ) < (tile n x i:ℝ)*2^n+2^n := by
    constructor <;> linarith only [hi,show 0 < (2:ℝ)^n by positivity]
  exact_mod_cast he

theorem Whole.chart (h : Whole loc P T n x) :
    Chart loc P x (center n x) T (2^n) := by
  have he : T.image loc = Relative.block (corner n x) n := by
    ext y
    rw [mem_block,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (h.exact i).mp hi
    intro hy
    have he' := h.right y hy
    exact ⟨P y,(h.exact _).mpr (by rwa [he']),he'⟩
  have hd : (T.card:ℝ) = ((2^n:ℕ):ℝ)^3 := by
    have hinj : Set.InjOn loc T := fun i hi j hj he' =>
      (h.left i hi).symm.trans ((congrArg P he').trans (h.left j hj))
    rw [← Finset.card_image_of_injOn hinj,he,Relative.block,NonGaussian.Encounter.cube_card,
      Nat.cast_pow]
  refine ⟨⟨fun i hi => (h.exact i).mpr (quarter hi),fun y hy => h.right _ (quarter hy),?_⟩,
    h.left,?_,hd.ge⟩
  · rw [hd]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  intro i hi
  exact region_mono x (by omega : 2^n ≤ 3*2^n)
    (block_in x n (mem_block.mpr ((h.exact i).mp hi)))

theorem Whole.part (h : Whole loc P T n x) (hm : m ≤ n) {i : I} (hi : i ∈ T) :
    Whole loc P (cell loc T m (loc i)) m (loc i) := by
  have h₀ := (h.exact i).mp hi
  refine ⟨fun j => ?_,fun j hj => h.left j (Finset.mem_filter.mp hj).1,
    fun y hy => h.right y ((NonGaussian.Height.tile_mono hm hy).trans h₀)⟩
  rw [cell,Finset.mem_filter,h.exact]
  exact and_iff_right_of_imp (fun hj => (NonGaussian.Height.tile_mono hm hj).trans h₀)

theorem Whole.reflexive (h : Whole loc P T n x) : cell loc T n x = T := by
  exact Finset.filter_true_of_mem fun i hi => (h.exact i).mp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
