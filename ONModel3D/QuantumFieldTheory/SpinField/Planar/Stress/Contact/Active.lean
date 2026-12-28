module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Switch

/-! Extract the active leg from the isolated product. All remaining windows
use the same unshifted magnetic tests outside their comparison cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff


namespace ContactGrid

variable {n j : ℕ} {b : Spacing} {bottom : Bool} {x : Site} {Y : Finset Site}
    {i : Fin (n+1)} {f : Fin (n+1) → SpinTest 2} {l : Fin (n+1) → Fin 2}
    {X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

def Covers (b : Spacing) (x : Site) (Y : Finset Site) : Prop :=
  ∀ y, b.val * ‖y - x‖ ≤ 3 → y ∈ Y

theorem nearRadius_le (hb : b.val ≤ 1) (j : ℕ) : b.val * nearRadius b j ≤ 3 := by
  have ht : (nearRadius b j : ℝ) < 2 * shellSize j / b.val + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two (shellSize_pos j).le) b.property.le)
  have hl := mul_lt_mul_of_pos_left ht b.property
  rw [mul_add, mul_div_cancel₀ _ b.property.ne', mul_one] at hl
  linarith only [hl, hb, shellSize_le_one j]

theorem near_mem_box {y : Site}
    (h : shellCut j bottom (position b x - position b y) ≠ 0) :
    y - x ∈ box (nearRadius b j) :=
  mem_box_norm.mpr ((le_div_iff₀' b.property).mpr (near_site h) |>.trans (Nat.le_ceil _))

theorem position_shift (b : Spacing) (x y : Site) :
    position b x - position b (x + y) = -position b y := by
  funext k
  simp [position, mul_add]

theorem active_window (hb : b.val ≤ 1) (hy : Covers b x Y)
    (z : Spacing → Spacing) (f : Fin (n+1) → SpinTest 2) (l : Fin (n+1) → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin (n+1)) (σ : SpinConfiguration 2) :
    window z b (l i) Y (frozenWeight b f l j bottom i x i) σ =
      f i (position b x) (l i) * radialWindow z b j bottom (l i) (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  let V := (box (nearRadius b j)).image (x + ·)
  have hs : V ⊆ Y := by
    intro y hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    refine hy _ ?_
    rw [add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (mem_box_norm.mp hv) b.property.le).trans
      (nearRadius_le hb j)
  unfold radialWindow window
  rw [← Finset.sum_subset hs, Finset.sum_image (add_right_injective x).injOn,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [frozenWeight, legCut, ite_true, position_shift, radialWeight, QFTInfra.Lattice.MaximalCorrelation.translate]
    ring
  · intro y _ hn
    have hz : shellCut j bottom (position b x - position b y) = 0 := by
      by_contra hh
      exact hn (Finset.mem_image.mpr ⟨y - x, near_mem_box hh, add_sub_cancel _ _⟩)
    simp [frozenWeight, legCut, hz]

def otherWeight (b : Spacing) (f : Fin (n+1) → SpinTest 2) (l : Fin (n+1) → Fin 2)
    (i : Fin (n+1)) (k : Fin n) (y : Site) : ℝ :=
  f (i.succAbove k) (position b y) (l (i.succAbove k))

theorem isolated_packet (hb : b.val ≤ 1) (hy : Covers b x Y)
    (z : Spacing → Spacing) (f : Fin (n+1) → SpinTest 2) (l : Fin (n+1) → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin (n+1)) (r : ℕ) (σ : SpinConfiguration 2) :
    packet z b l (fun _ => Y) (isolatedWeight b f l j bottom i x r) σ =
      (f i (position b x) (l i) * radialWindow z b j bottom (l i) (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) *
        packet z b (l ∘ i.succAbove) (fun _ => Y) (cutWeight r x (otherWeight b f l i)) σ := by
  have he : isolatedWeight b f l j bottom i x r i = frozenWeight b f l j bottom i x i := by
    funext y
    simp [isolatedWeight]
  unfold packet
  rw [Fin.prod_univ_succAbove _ i, he, active_window hb hy]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hj : i.succAbove k ≠ i := Fin.succAbove_ne _ _
  simp [window, isolatedWeight, cutWeight, otherWeight, hj]

theorem isolated_moment (hb : b.val ≤ 1) (hy : Covers b x Y)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (f : Fin (n+1) → SpinTest 2) (l : Fin (n+1) → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin (n+1)) (r : ℕ) :
    packetMoment ν X z b l x (fun _ => Y) (isolatedWeight b f l j bottom i x r) =
      f i (position b x) (l i) *
        packetMoment ν (X * radialWindow z b j bottom (l i)) z b
          (l ∘ i.succAbove) x (fun _ => Y) (cutWeight r x (otherWeight b f l i)) := by
  rw [packetMoment, packetMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [isolated_packet hb hy, Pi.mul_apply]
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
