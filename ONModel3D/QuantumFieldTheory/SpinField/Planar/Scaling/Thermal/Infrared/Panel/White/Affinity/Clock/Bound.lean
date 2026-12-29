module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Clock.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every stopping cell both tables and their marginal crossing probabilities are evaluated in one free box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm (BondState)
open Classical
open Length (in_band)
open Scaling.Equator.Window.Ramp.Budget.Trial
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift (Pair Test)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Bad)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock (Witness Track Grid value)

namespace Clock

variable (β : Length.Band) (g : Grid)

def law (β : Length.Band) (g : Grid) := XY.freeLaw β g.Λ

theorem comparison {γ C : ℝ} {i j K : ℕ} (h : Contract β γ C K)
    (hm : K ≤ g.m) (hs : i+j ≤ g.l+1)
    (u : BondState (g.left.domain i)) (v : BondState (g.right.domain j)) :
    coupled β (law β g) u v (fun _ _ => 1) ≤ 2 * separate β (law β g) u v (fun _ _ => 1) ∧
    (¬ Bad g.core (g.left.wall i) u → ¬ Bad g.shell (g.right.wall j) v →
      ∀ F : Pair, Test g.core g.shell F → (∀ σ τ, 0 ≤ F σ τ) →
        |coupled β (law β g) u v F - separate β (law β g) u v F| ≤
          C * ((g.radius i:ℝ) / g.reverse j)^(2*γ) * separate β (law β g) u v F) :=
  h g.x g.Λ g.r g.n (g.radius i) (g.reverse j) g.start (g.start_le i)
    (g.separated hm hs) (g.reverse_le j) g.inside u v

private theorem live_le {U : Finset Site} (t : Track U) (Λ : Finset Site) (i : ℕ) :
    mass β (XY.freeLaw β Λ) (t.live (i+1)) ≤ Arm.loss β Λ (t.domain (i+1)) U (t.wall (i+1)) := by
  rw [Track.live]
  exact mass_le β (XY.freeLaw β Λ) (Finset.filter_subset_filter _ (Finset.subset_univ _))

def Crossings (a D : ℝ) : Prop :=
  ∀ (x : Site) (Λ : Finset Site) (r L : ℕ),
    1 ≤ r → r ≤ L → move x (box L) ⊆ Λ →
      Arm.loss β Λ (move x (box L)) (move x (box r)) (move x (cubeWall L)) ≤
        D * ((r : ℝ) / L) ^ a ∧
      Arm.loss β Λ (Λ \ move x (box (r - 1))) (Λ \ move x (box (L - 1)))
        (move x (cubeWall r)) ≤ D * ((r : ℝ) / L) ^ a


variable {a α D : ℝ} {i j : ℕ}

private theorem left_mass (h : Crossings β a D) (hD : 1 ≤ D) (ha : α ≤ a) (hi : i ≤ g.l+2) :
    mass β (law β g) (g.left.live i) ≤ D * g.rate α ^ i := by
  cases i with
  | zero =>
    rw [Track.live,mass,Thermal.Infrared.Arm.total (Length.in_band β.property).1.le,pow_zero,mul_one]
    exact hD
  | succ i =>
    have hu := (h g.x g.Λ g.r (g.radius (i+1)) g.start (g.start_le _) (g.radius_inside hi)).1
    exact (live_le β g.left g.Λ i).trans (hu.trans
      (mul_le_mul_of_nonneg_left (g.inner_ratio ha _) (zero_le_one.trans hD)))

private theorem right_mass (h : Crossings β a D) (hD : 1 ≤ D)
    (ha : α ≤ a) (ha₀ : 0 ≤ a) (hj : j ≤ g.l+2) :
    mass β (law β g) (g.right.live j) ≤ D * g.rate α ^ j := by
  cases j with
  | zero =>
    rw [Track.live,mass,Thermal.Infrared.Arm.total (Length.in_band β.property).1.le,pow_zero,mul_one]
    exact hD
  | succ j =>
    have hu := (h g.x g.Λ (g.reverse (j+1)) g.n
      (g.reverse_pos _) (g.reverse_le _) g.inside).2
    exact (live_le β g.right g.Λ j).trans (hu.trans
      (mul_le_mul_of_nonneg_left (g.outer_ratio ha ha₀ hj) (zero_le_one.trans hD)))

private theorem product_mass {A B : Finset Site} {S : Finset (BondState A)} {T : Finset (BondState B)}
    (h : Crossings β a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (hij : i+j ≤ g.l)
    (hs : mass β (law β g) S ≤ mass β (law β g) (g.left.live i))
    (ht : mass β (law β g) T ≤ mass β (law β g) (g.right.live j)) :
    mass β (law β g) S * mass β (law β g) T ≤ D^2 * g.rate α ^ (i+j) := by
  have hl := hs.trans (left_mass β g h hD ha (by omega))
  have hr := ht.trans (right_mass β g h hD ha ha₀ (by omega))
  refine (mul_le_mul hl hr (mass_nonneg β _ _) ((mass_nonneg β _ _).trans hl)).trans_eq ?_
  rw [pow_add]
  ring

variable {F G : Pair} {γ C : ℝ} {K p : ℕ}

private theorem terminal (w : Witness g.core g.shell F G)
    (hc : Contract β γ C K) (hm : K ≤ g.m)
    (h : Crossings β a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (S : Finset (BondState (g.left.domain p)))
    (hij : i+j = g.l) (hp : p+j ≤ g.l+1)
    (hs : mass β (law β g) S ≤ mass β (law β g) (g.left.live i)) :
    value (law β g) F G (row β S) (row β (g.right.live j)) ≤ g.price C D α := by
  have hh := product_mass β g h hD ha ha₀ hij.le hs
    (le_refl (mass β (law β g) (g.right.live j)))
  refine (cells β w (law β g) S (g.right.live j) (E := 3)
    (fun u _ v _ => crude β w (comparison β g hc hm hp u v).1)).trans ?_
  rw [hij] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [Grid.price,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    ((mul_nonneg (mass_nonneg β _ _) (mass_nonneg β _ _)).trans hh)

private theorem success (w : Witness g.core g.shell F G)
    (hc : Contract β γ C K) (hm : K ≤ g.m) (hC : 1 ≤ C) (hg : α ≤ 4*γ)
    (h : Crossings β a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a)
    (hij : i+j < g.l) :
    value (law β g) F G (row β (g.left.hit i)) (row β (g.right.hit j)) ≤ g.price C D α := by
  have hh := product_mass β g h hD ha ha₀ hij.le (hit_le β g.left (law β g) i) (hit_le β g.right (law β g) j)
  have hs : (i+1)+(j+1) ≤ g.l+1 := by omega
  have he : 0 ≤ C * ((g.radius (i+1):ℝ) / g.reverse (j+1))^(2*γ) :=
    mul_nonneg (zero_le_one.trans hC) (by positivity)
  refine (cells β w (law β g) (g.left.hit i) (g.right.hit j) (fun u hu v hv =>
    sharp β w he ((comparison β g hc hm hs u v).2
      (g.left.success i hu) (g.right.success j hv)))).trans ?_
  have hr := g.rate_pos α
  refine (mul_le_mul (g.gap_ratio hg C hij) hh
    (mul_nonneg (mass_nonneg β _ _) (mass_nonneg β _ _)) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hij.le,Grid.price]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)) (by positivity)

theorem bound (w : Witness g.core g.shell F G)
    (hc : Contract β γ C K) (hm : K ≤ g.m) (hC : 1 ≤ C) (hg : α ≤ 4*γ)
    (h : Crossings β a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a) :
    (∫ σ, F σ σ ∂(law β g).toMeasure) + (∫ σ, ∫ τ, G σ τ ∂(law β g).toMeasure ∂(law β g).toMeasure) ≤
      ((g.l:ℝ)+1)^2 * ((3+C^2)*D^2) * g.rate α ^ g.l := by
  rw [mul_assoc]
  refine stop β w (L := g.left) (R := g.right) (g.price_nonneg C D α)
    (fun i j hij => success β g w hc hm hC hg h hD ha ha₀ hij) ?_ ?_
  · intro i j hij
    exact terminal β g w hc hm h hD ha ha₀ (g.left.hit i)
      hij (by omega) (hit_le β g.left (law β g) i)
  exact terminal β g w hc hm h hD ha ha₀ (g.left.live g.l) (Nat.add_zero _) (by omega) le_rfl

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
