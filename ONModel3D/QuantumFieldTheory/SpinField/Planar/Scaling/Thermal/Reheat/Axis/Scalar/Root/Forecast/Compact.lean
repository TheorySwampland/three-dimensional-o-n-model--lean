module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact
import Mathlib.Tactic.Linarith

/-! The product of exterior window supports is compact and avoids
the collision set. Moving-point convergence there yields a common
integrable majorant for the rounded cell readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior)
open Planar.Recovery (location)
open Infrared.Moving (sample scaledMesh scaledUnit word)
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Window (raw)
open Infrared.Moving (unitLaw)
open FirstZero.Ball (integrate)
open Critical.Interaction
open scoped InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D η c C Δ ε : ℝ} {X : ℕ → Table} {F : Entries}

open Integral (tests)

def region (A : Block) := {x : Config 2 A.n | ∀ i, x i ∈ tsupport ⇑(A.f i)}

def weighted (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Table)
    (i j : Fin 3) (A : Block) (k : ℕ) (x : Config 2 A.n) :=
  entry (b k) (z k) (X k i j) A.l (Collision.cell (a k) ∘ x) * tests (a k) A.f x

variable {A : Block}

theorem region_compact (hA : Exterior A) : IsCompact (region A) :=
  isCompact_pi_infinite (s := fun j => tsupport ⇑(A.f j)) hA.compact

theorem region_outside (hA : Exterior A) : region A ⊆ Sphere.exterior A.n := by
  intro x hx
  refine ⟨?_,fun i => hA.outer i _ (hx i)⟩
  intro i j he
  by_contra h
  exact Set.disjoint_left.mp (hA.separate h) (hx i) (he.symm ▸ hx j)

theorem separated (hA : Exterior A) {x : Config 2 A.n} (hx : x ∈ region A) :
    Function.Injective (Fin.cons (0 : Point 2) x) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => (hA.good i).nonzero (hx i) hi,
    (region_outside hA hx).1⟩

private theorem active {x : Config 2 A.n} (hx : (∏ i, A.f i (x i)) ≠ 0) :
    x ∈ region A :=
  fun i => subset_tsupport _ (fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h))

theorem pointwise (h : Reads b a z X F) (ha : Vanishing a) (i j : Fin 3)
    (hA : Exterior A) (x : Config 2 A.n) :
    Tendsto (fun k => weighted b a z X i j A k x) atTop
      (𝓝 (F A.n A.l x i j 0 * ∏ l, A.f l (x l))) := by
  let w := fun k => Collision.cell (a k) ∘ x
  have hw : Tendsto (fun k => position (a k) ∘ w k) atTop (𝓝 x) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  by_cases hx : x ∈ region A
  · have he : relative x 0 = x := funext fun _ => sub_zero _
    have hv := h.limit A.l (separated hA hx) i j (w := w) (by rw [he]; exact hw)
    refine hv.mul (tendsto_finsetProd Finset.univ fun l _ => ?_)
    exact ((A.f l).continuous.tendsto _).comp (tendsto_pi_nhds.mp hw l)
  have hz : (∏ l, A.f l (x l)) = 0 := Classical.byContradiction fun hn => hx (active hn)
  rw [hz,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw.eventually ((region_compact hA).isClosed.isOpen_compl.eventually_mem hx)]
    with k hk
  have he : tests (a k) A.f x = 0 :=
    Classical.byContradiction fun hn => hk (active (A := A) hn)
  rw [weighted,he,mul_zero]

theorem bound (h : Reads b a z X F) (ha : Vanishing a) (i j : Fin 3) (hA : Exterior A) :
    ∃ B > (0:ℝ), ∀ᶠ k in atTop, ∀ w : Fin A.n → Site, position (a k) ∘ w ∈ region A →
      |entry (b k) (z k) (X k i j) A.l w| ≤ B := by
  have hr := (continuous (Reads.regular h ha) i j A.l).mono (region_outside hA)
  obtain ⟨B,hB⟩ := (region_compact hA).exists_bound_of_continuousOn hr
  let P (q : ℕ × Config 2 A.n) := ∀ w : Fin A.n → Site, position (a q.1) ∘ w = q.2 →
    |entry (b q.1) (z q.1) (X q.1 i j) A.l w| ≤ |B| + 1
  have hp : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝ˢ (region A), P q := by
    refine (region_compact hA).mem_prod_nhdsSet_of_forall ?_
    intro y hy
    obtain ⟨δ,hδ,he⟩ := h A.l y 0 (separated hA hy) i j 1 one_pos
    rw [show relative y 0 = y from funext fun _ => sub_zero _] at he
    have hu := (hB y hy).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at hu
    change ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 y, P q
    filter_upwards [he.prod_mk (Metric.ball_mem_nhds y hδ)] with q hq w hw
    have hh := hq.1 w (by rw [hw]; exact hq.2)
    rw [Real.dist_eq] at hh
    refine (abs_le.mpr ⟨?_,?_⟩)
    · linarith only [(abs_le.mp hh).1,(abs_le.mp hu).1]
    · linarith only [(abs_le.mp hh).2,(abs_le.mp hu).2]
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [hp.curry] with k hk w hw
  exact hk.self_of_nhdsSet _ hw w rfl

theorem dominated (h : Reads b a z X F) (ha : Vanishing a) (i j : Fin 3) (hA : Exterior A) :
    ∃ H : Config 2 A.n → ℝ, Integrable H ∧ ∀ᶠ k in atTop, ∀ x,
      ‖weighted b a z X i j A k x‖ ≤ H x := by
  obtain ⟨B,hB,hb⟩ := bound h ha i j hA
  obtain ⟨K,L,hK,_,hL,hl⟩ := Integral.compact hA.compact
  let T := Integral.box K A.n
  have ht : IsCompact T := isCompact_univ_pi fun _ => hK
  refine ⟨T.indicator (fun _ => B*L), (integrable_indicator_iff ht.measurableSet).mpr
    (integrableOn_const ht.measure_lt_top.ne),?_⟩
  filter_upwards [hb,Tendsto.eventually_le_const zero_lt_one ha] with k hk hk' x
  have hu := hl (a k) hk' x
  rw [weighted,Real.norm_eq_abs,abs_mul]
  by_cases he : tests (a k) A.f x = 0
  · rw [he,abs_zero,mul_zero]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB.le hL) _
  rw [Set.indicator_of_mem (hu.2 he)]
  exact mul_le_mul (hk _ (active (A := A) he)) hu.1 (abs_nonneg _) hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
