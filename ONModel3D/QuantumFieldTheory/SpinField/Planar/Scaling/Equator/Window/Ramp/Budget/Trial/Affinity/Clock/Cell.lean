module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Stop

/-! Every visited rectangle pays the same power. At a double
success the unused gap supplies the missing powers of the rate.
At the terminal diagonal the two prefixes already suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

namespace Grid

variable (g : Grid) {F G : Pair} {γ C D a α : ℝ} {K i j p : ℕ}

def price (C D α : ℝ) := (3+C^2) * D^2 * g.rate α ^ g.l

theorem price_nonneg (C D α : ℝ) : 0 ≤ g.price C D α := by
  have hr := g.rate_pos α
  unfold price
  positivity

theorem terminal (w : Witness g.core g.shell F G)
    (hc : Contract γ C K) (hm : K ≤ g.m)
    (h : Crossings a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (S : Finset (BondState (g.left.domain p)))
    (hij : i+j = g.l) (hp : p+j ≤ g.l+1)
    (hs : mass g.law S ≤ mass g.law (g.left.live i)) :
    value g.law F G (row S) (row (g.right.live j)) ≤ g.price C D α := by
  have hh := g.product_mass h hD ha ha₀ hij.le hs
    (le_refl (mass g.law (g.right.live j)))
  refine (w.cells g.law S (g.right.live j) (E := 3)
    (fun u _ v _ => w.crude (g.comparison hc hm hp u v).1)).trans ?_
  rw [hij] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [price,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    ((mul_nonneg (mass_nonneg ..) (mass_nonneg ..)).trans hh)

theorem success (w : Witness g.core g.shell F G)
    (hc : Contract γ C K) (hm : K ≤ g.m) (hC : 1 ≤ C) (hg : α ≤ 4*γ)
    (h : Crossings a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (hij : i+j < g.l) :
    value g.law F G (row (g.left.hit i)) (row (g.right.hit j)) ≤ g.price C D α := by
  have hh := g.product_mass h hD ha ha₀ hij.le (g.left.hit_le g.law i) (g.right.hit_le g.law j)
  have hs : (i+1)+(j+1) ≤ g.l+1 := by omega
  have he : 0 ≤ C * ((g.radius (i+1):ℝ) / g.reverse (j+1))^(2*γ) :=
    mul_nonneg (zero_le_one.trans hC) (by positivity)
  refine (w.cells g.law (g.left.hit i) (g.right.hit j) (fun u hu v hv =>
    w.sharp he ((g.comparison hc hm hs u v).2
      (g.left.success i hu) (g.right.success j hv)))).trans ?_
  have hr := g.rate_pos α
  refine (mul_le_mul (g.gap_ratio hg C hij) hh
    (mul_nonneg (mass_nonneg ..) (mass_nonneg ..)) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hij.le,price]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)) (by positivity)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
