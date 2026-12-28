module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Two wired boxes with centers 40s apart. In the first comparison
one exterior endpoint remains wired. The second comparison is on the
original free graph, so its limit is the actual two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Critical.Drop (axial)
open NonGaussian (betaChi)
open scoped Topology

namespace Wire

def center (s : ℕ) : Site := Pi.single 0 ((40*s : ℕ) : ℤ)

def right (s N : ℕ) (x : ↥(box N)) : Option ↥(box N) :=
  if x.val - center s ∈ box s then none else some x

def both (s N : ℕ) (x : ↥(box N)) : Option (Option ↥(box N)) :=
  if x.val ∈ box s then none else some (right s N x)

def oneEnd {β : ℝ} (hb : 0 ≤ β) (s N : ℕ) (x : Site) : ℝ :=
  if hx : x ∈ box N then
    response (Ring.identify (freeGraph hb (box N)) (right s N)) 1
      (right s N ⟨x,hx⟩) none
  else 0

def twoEnds {β : ℝ} (hb : 0 ≤ β) (s N : ℕ) : ℝ :=
  response (Ring.identify (freeGraph hb (box N)) (both s N)) 1 none (some none)

/-- The volume times the square root of the same row's density. -/
def weight (β : ℝ) (s : ℕ) : ℝ := Real.sqrt ((s : ℝ)^3 * X β s)

/-- The two weak-end comparisons are kept separate, since the graph
after identifying an exterior block is no longer an ordinary free box.
The pole estimate is needed only at the fixed aspect ratio 40. -/
structure Input where
  c : ℝ
  K : ℝ
  pos : 0 < c
  bound : 0 < K
  pole : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
    ∃ᶠ N in atTop, c * Real.exp (-(40 * (s : ℝ)) * m β) ≤ twoEnds (in_band hb).1.le s N
  merged : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
    ∀ᶠ N in atTop, twoEnds (in_band hb).1.le s N * weight β s ≤
      K * ∑ x ∈ box (10*s), oneEnd (in_band hb).1.le s N x
  ordinary : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
    ∀ᶠ N in atTop, ∀ x ∈ box (10*s), oneEnd (in_band hb).1.le s N x * weight β s ≤
      K * ∑ y ∈ box (3*s), freeResponse (in_band hb).1.le (box N) x (center s + y)

variable {β : ℝ} {s : ℕ}

theorem Input.sum (h : Input) (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hs : 1 ≤ s) :
    h.c * Real.exp (-(40 * (s : ℝ)) * m β) * weight β s ^ 2 ≤
      h.K^2 * ∑ x ∈ box (10*s), ∑ y ∈ box (3*s),
        spinTwoPoint (XY.freeState β) (center s + y - x) := by
  have hK := h.bound
  have hw : 0 ≤ weight β s := Real.sqrt_nonneg _
  apply ge_of_tendsto_of_frequently ((tendsto_finsetSum (box (10*s)) fun x _ =>
    tendsto_finsetSum (box (3*s)) fun y _ =>
      tendsto_freeResponse (in_band hb).1.le StatisticalMechanics.eventually_subset_box x
        (center s + y)).const_mul (h.K^2))
  refine ((h.pole β hb s hs).and_eventually
    ((h.merged β hb s hs).and (h.ordinary β hb s hs))).mono fun N hN => ?_
  obtain ⟨hp,hm,ho⟩ := hN
  rw [sq, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp hw).trans hm) hw).trans ?_
  rw [mul_assoc,Finset.sum_mul,sq,mul_assoc h.K h.K]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum ho

theorem point (hb : β ∈ Set.Ioc 0 betaChi) {x y : Site}
    (hx : x ∈ box (10*s)) (hy : y ∈ box (3*s)) :
    spinTwoPoint (XY.freeState β) (center s + y - x) ≤ axial (XY.freeState β) (20*s) := by
  have ha := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)).2
  have hb' := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy 0)).1
  refine ((free_regular hb).le_axial _ 0).trans ((free_regular hb).axial_antitone ?_)
  rw [Pi.sub_apply, Pi.add_apply, center, Pi.single_eq_same]
  omega

theorem sum_le (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) :
    (∑ x ∈ box (10*s), ∑ y ∈ box (3*s), spinTwoPoint (XY.freeState β) (center s + y - x)) ≤
      (21^3 * 7^3) * (s : ℝ)^6 * axial (XY.freeState β) (20*s) := by
  have hu := StatisticalMechanics.Stiffness.Compact.box_card_le 10 hs
  have hv := StatisticalMechanics.Stiffness.Compact.box_card_le 3 hs
  norm_num at hu hv
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => point hb hx hy).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (free_regular hb |>.axial_nonneg _)
  exact (mul_le_mul hu hv (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end Wire
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
