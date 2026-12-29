module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Definition

/-! Common integral dimensions for the two angular periods. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open UniqueCFT.Entropy

structure Cell where
  q₁ : ℕ+
  q₂ : ℕ+

namespace Cell

variable (c : Cell)

def pitch : ℕ := 8*(c.q₁.val+1)*(c.q₂.val+1)
def width : ℕ := c.pitch*c.q₂.val
def height : ℕ := c.pitch*c.q₁.val
def xGap : ℕ := 8*(c.q₂.val+1)*c.q₂.val
def yGap : ℕ := 8*(c.q₁.val+1)*c.q₁.val
def innerWidth : ℕ := c.xGap*c.q₁.val
def innerHeight : ℕ := c.yGap*c.q₂.val
def depth : ℕ := 4*(c.q₁.val+1)*(c.q₂.val+1)*c.q₁.val*c.q₂.val

theorem width_eq : c.innerWidth+c.xGap = c.width := by
  unfold innerWidth xGap width pitch
  ring

theorem height_eq : c.innerHeight+c.yGap = c.height := by
  unfold innerHeight yGap height pitch
  ring

theorem twice_depth_eq : 2*c.depth = c.q₁.val*c.width := by
  unfold depth width pitch
  ring

theorem pitch_pos : 0 < c.pitch := by unfold pitch; positivity
theorem width_pos : 0 < c.width := Nat.mul_pos c.pitch_pos c.q₂.pos
theorem height_pos : 0 < c.height := Nat.mul_pos c.pitch_pos c.q₁.pos

theorem depth_pos : 0 < c.depth := by
  have := c.q₁.pos
  have := c.q₂.pos
  unfold depth
  positivity

def layout (n k : ℕ+) (guard : ℕ) (shift : Sweep.Site) : Layout where
  shift := shift
  T := ⟨8*(c.depth*n.val), by have := c.depth_pos; have := n.pos; positivity⟩
  d := ⟨c.width*n.val, Nat.mul_pos c.width_pos n.pos⟩
  u := ⟨c.height*n.val+8*k.val, Nat.add_pos_left (Nat.mul_pos c.height_pos n.pos) _⟩
  b₀ := ⟨8*k.val, Nat.mul_pos (by decide) k.pos⟩
  s := ⟨c.height*n.val+8*k.val+c.width*n.val, by
    exact Nat.add_pos_right _ (Nat.mul_pos c.width_pos n.pos)⟩
  R := ⟨2*k.val, Nat.mul_pos (by decide) k.pos⟩
  h := c.height*n.val-1
  D := c.innerWidth*n.val
  F := c.innerHeight*n.val
  q₁ := c.q₁.val
  q₂ := c.q₂.val
  R' := guard
  L := c.depth*n.val
  gap := 2*k.val+1
  k := k.val
  b := 2*(c.depth*n.val)-(2*k.val+1)

theorem layout_geometry (n k : ℕ+) (guard : ℕ) (shift : Sweep.Site)
    (hx : 32*guard ≤ c.xGap*n.val) (hy : 32*guard ≤ c.yGap*n.val) :
    let g := c.layout n k guard shift
    Light.Slab.Inner.Geometry g.T g.d g.h g.D g.F g.q₁ g.q₂ g.R' := by
  have hh : c.height*n.val-1+1 = c.height*n.val := by
    have := Nat.mul_pos c.height_pos n.pos
    omega
  refine ⟨c.q₁.pos,c.q₂.pos,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 8*(c.depth*n.val) = 4*c.q₁.val*(c.width*n.val)
    unfold depth width pitch
    ring
  · change 8*(c.depth*n.val) = 4*c.q₂.val*(c.height*n.val-1+1)
    rw [hh]
    unfold depth height pitch
    ring
  · change (c.q₁.val+1)*(c.innerWidth*n.val) = c.q₁.val*(c.width*n.val)
    unfold innerWidth xGap width pitch
    ring
  · change (c.q₂.val+1)*(c.innerHeight*n.val) = c.q₂.val*(c.height*n.val-1+1)
    rw [hh]
    unfold innerHeight yGap height pitch
    ring
  · change Even (c.innerWidth*n.val)
    refine ⟨4*(c.q₂.val+1)*c.q₂.val*c.q₁.val*n.val, ?_⟩
    unfold innerWidth xGap
    ring
  · change Even (c.innerHeight*n.val)
    refine ⟨4*(c.q₁.val+1)*c.q₁.val*c.q₂.val*n.val, ?_⟩
    unfold innerHeight yGap
    ring
  · change c.innerWidth*n.val+32*guard ≤ c.width*n.val
    rw [← c.width_eq, Nat.add_mul]
    exact Nat.add_le_add_left hx _
  · change c.innerHeight*n.val+32*guard ≤ c.height*n.val-1+1
    rw [hh, ← c.height_eq, Nat.add_mul]
    exact Nat.add_le_add_left hy _
  · change 32*guard ≤ c.innerWidth*n.val
    exact hx.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ c.q₁.pos))
  · change 32*guard ≤ c.innerHeight*n.val
    exact hy.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ c.q₂.pos))

theorem layout_fits (n k : ℕ+) {J : ℕ} {K : ℕ → ℝ}
    {s₀ C M : ℕ} {r : ℝ} {m : ℕ} {B E : Finset Sweep.Site} (shift : Sweep.Site)
    (hq₁ : 4 ≤ c.q₁.val) (hq₂ : 4 ≤ c.q₂.val)
    (hx : 32*(J*m) ≤ c.xGap*n.val) (hy : 32*(J*m) ≤ c.yGap*n.val)
    (hm : 0 < m) (hM : M ≤ m) (hR : M ≤ 2*k.val)
    (hL : 100*m < c.depth*n.val) (hL' : c.depth*n.val ≤ ⌊r*s₀⌋₊)
    (ht : 8*(c.depth*n.val) ≤ C*m)
    (ht' : 8*(c.depth*n.val) ≤ C*(2*k.val))
    (hs : c.height*n.val+8*k.val+c.width*n.val ≤ C*(2*k.val))
    (hw : 8*k.val+2 ≤ c.width*n.val)
    (hc : K c.q₁.val * ((8*k.val : ℝ)+(2*k.val+1)) + 2*k.val ≤ m)
    (hi : ∀ z ∈ Light.Slab.Angular.edgeNeighbourhood B,
      |2*(z 0+shift 0)-(c.width*n.val : ℤ)|+32*(J*m : ℤ)+2 ≤ (c.innerWidth*n.val : ℤ) ∧
      |2*(z 1+shift 1)-(c.height*n.val+8*k.val : ℤ)|+32*(J*m : ℤ)+2 ≤
        (c.innerHeight*n.val : ℤ))
    (he : ∀ y ∈ E, ¬ (0 ≤ y 0+shift 0 ∧ y 0+shift 0 < (c.width*n.val : ℤ) ∧
      0 ≤ y 1+shift 1 ∧ y 1+shift 1 < (c.height*n.val+8*k.val : ℤ))) :
    (c.layout n k (J*m) shift).Fits J K s₀ C M r m B E := by
  have hk := k.pos
  have hh := Nat.mul_pos c.height_pos n.pos
  have hdn : c.width*n.val ≤ 2*(c.depth*n.val) := by
    rw [← Nat.mul_assoc, c.twice_depth_eq, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ c.q₁.pos
  refine
    { x_repeats := hq₁
      y_repeats := hq₂
      geometry := c.layout_geometry n k (J*m) shift hx hy
      guard := le_rfl
      order_pos := hm
      order_large := hM
      depth_room := hL
      depth_bound := hL'
      period := rfl
      period_order := ht
      width_even := even_two_mul _
      width_large := hR
      width_x := ?_
      width_outer := ?_
      width_gap := ?_
      width_short := ?_
      width_seam := ?_
      width_top := ?_
      time_scale := ht'
      board_scale := hs
      gap_odd := rfl
      time_split := ?_
      height_split := ?_
      x_alignment := ?_
      y_alignment := ?_
      short_alignment := ⟨k.val,rfl⟩
      board_alignment := ?_
      gap_fit := ?_
      short_fit := ?_
      spend := ?_
      interior := ?_
      exterior := ?_ }
  · change 2*(2*k.val) ≤ c.width*n.val; omega
  · change 2*(2*k.val) ≤ c.height*n.val+8*k.val+c.width*n.val-c.width*n.val; omega
  · change 2*(2*k.val) ≤ c.width*n.val-(2*k.val+1)-1; omega
  · change 2*k.val ≤ 8*k.val; omega
  · change 2*k.val ≤ 2*k.val+1; omega
  · change 2*k.val ≤ c.height*n.val+8*k.val+c.width*n.val-(c.height*n.val+8*k.val)
    omega
  · change 2*(c.depth*n.val)-(2*k.val+1)+(2*k.val+1) = 2*(c.depth*n.val)
    omega
  · change c.height*n.val+8*k.val = c.height*n.val-1+1+8*k.val
    omega
  · change 8 ∣ c.width*n.val
    exact ⟨(c.q₁.val+1)*(c.q₂.val+1)*c.q₂.val*n.val, by unfold width pitch; ring⟩
  · change 8 ∣ c.height*n.val+8*k.val
    exact ⟨(c.q₁.val+1)*(c.q₂.val+1)*c.q₁.val*n.val+k.val, by unfold height pitch; ring⟩
  · change 8 ∣ c.height*n.val+8*k.val+c.width*n.val
    exact ⟨(c.q₁.val+1)*(c.q₂.val+1)*c.q₁.val*n.val+k.val+
      (c.q₁.val+1)*(c.q₂.val+1)*c.q₂.val*n.val, by unfold height width pitch; ring⟩
  · change 0 < 2*k.val+1 ∧ 2*k.val+1 < c.width*n.val/2
    omega
  · change 0 < 8*k.val ∧ 8*k.val < min (c.width*n.val)
      (min (c.height*n.val+8*k.val)
        (c.height*n.val+8*k.val+c.width*n.val-(c.height*n.val+8*k.val)))
    omega
  · change K c.q₁.val * (((8*k.val : ℕ) : ℝ) + ((2*k.val+1 : ℕ) : ℝ)) +
      ((2*k.val : ℕ) : ℝ) ≤ m
    push_cast
    exact hc
  · exact hi
  · exact he

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
