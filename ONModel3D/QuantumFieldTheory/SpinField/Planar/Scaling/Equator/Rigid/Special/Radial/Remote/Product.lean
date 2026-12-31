module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! A fixed product of disjoint moving boxes admits both a scalar
bound and a prediction bound on a larger wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian Metric
open Planar.Stress (position)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg tendsto_radius_steps)
open Planar.Stress.Fixed.Construction (boxWord dist_position_le)
open Planar.Stress.Fixed.Gap.Compact (ApartAt)
open Mobius Mobius.Table
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial.Forecast (Experiment)
open Thermal.Exclusion.Detection
open scoped Topology

namespace Box

variable {U : Ultrafilter ℕ} {a : ℕ → Spacing} {n : ℕ} (X Y : Box U a)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R B A : ℝ} {m : Mesh ν F p Q R} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress.Fixed.Gap.Compact (ProductControl)
open Planar.Stress.Fixed.Gap.Infinity (product_price)
open Planar.Stress.Fixed.Construction.Transfer (group_bounded)
open Thermal.Exclusion.Delete.Exterior.Motion (WallCost)

def product (Z : Fin n → Box U a) (k : ℕ) :=
  boxWord (fun i => (Z i).center k) (fun i => (Z i).read k)

theorem scalar {Z : Fin n → Box U a} (h : Apart Z) {C : ℝ}
    (hc : ProductControl ν C) (hC : 0 < C) :
    ∀ᶠ k in U, |∫ σ, product Z k σ ∂ν.toMeasure| ≤ C^n * ∏ i, (Z i).bound := by
  filter_upwards [apart h,eventually_all.mpr fun i => (Z i).price,
    eventually_all.mpr fun i => (Z i).steps] with k hk hp hs
  refine (hc hs hk (X := fun i => (Z i).read k) (fun i => (hp i).1)
    (fun i => (hp i).2.1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun i _ => (hp i).2.2)
    (pow_nonneg hC.le _)

theorem outer {Z : Fin n → Box U a} (h : Apart Z) {C : ℝ}
    (hc : WallCost C) (hC : 0 < C) (ha : Tendsto (fun k => (a k).val) U (𝓝 0))
    {q : ℕ → ℕ} (hq : Tendsto (fun k => (a k).val * q k) U (𝓝 B))
    (hp : ∀ᶠ k in U, 0 < q k) (hf : ∀ i, ‖(Z i).point‖ + 4*(Z i).size < B) :
    Mixing.Priced ↑U q (product Z) (C^n * ∏ i, (Z i).bound) := by
  filter_upwards [apart h,eventually_all.mpr fun i => (Z i).price,
    eventually_all.mpr fun i => (Z i).steps,eventually_all.mpr fun i =>
      (Z i).fit ha hq (hf i),hp] with k hk ht hs hi hq'
  have hb (i) := (ht i).1
  have hd (i) := (ht i).2.1
  refine ⟨group_bounded hb (fun i => (Z i).center k) Finset.univ,?_,?_⟩
  · intro σ τ he
    unfold product boxWord
    refine Finset.prod_congr rfl fun i _ => hd i fun x hx => he ((Z i).center k + x) ?_
    exact Critical.Cut.box_subset (Nat.sub_le _ _) (hi i ((StatisticalMechanics.mem_move _ x).mpr
      (Critical.Cut.box_subset (by omega) hx)))
  refine (product_price hk (fun i => (show 0 < 2 by decide).trans_le (hs i)) hq' hi hC
    (fun i => hc _ (hs i)) hb hd).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun i _ => (ht i).2.2)
    (pow_nonneg hC.le _)

theorem pair {C : ℝ} (hc : WallCost C) (hC : 0 < C)
    (hxy : 10*(X.size+Y.size) < dist X.point Y.point)
    (ha : Tendsto (fun k => (a k).val) U (𝓝 0)) {q : ℕ → ℕ}
    (hq : Tendsto (fun k => (a k).val * q k) U (𝓝 B)) (hp : ∀ᶠ k in U, 0 < q k)
    (hx : ‖X.point‖ + 4*X.size < B) (hy : ‖Y.point‖ + 4*Y.size < B) :
    Mixing.Priced ↑U q (X.placed * Y.placed) (C^2 * (X.bound * Y.bound)) := by
  have hh : Apart ![X,Y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hxy |
      exact (show 10*(Y.size+X.size) < dist Y.point X.point by rw [add_comm,dist_comm]; exact hxy)
  have hf (i : Fin 2) : ‖(![X,Y] i).point‖ + 4*(![X,Y] i).size < B := by
    fin_cases i
    · exact hx
    · exact hy
  have he : product ![X,Y] = X.placed * Y.placed := by
    funext k σ
    rw [product,boxWord,Fin.prod_univ_two]
    rfl
  have ht := outer hh hc hC ha hq hp hf
  rw [he,Fin.prod_univ_two] at ht
  exact ht

theorem triple (Z : Box U a) {C : ℝ} (hc : ProductControl ν C) (hC : 0 < C)
    (hxy : 10*(X.size+Y.size) < dist X.point Y.point)
    (hxz : 10*(X.size+Z.size) < dist X.point Z.point)
    (hyz : 10*(Y.size+Z.size) < dist Y.point Z.point) :
    ∀ᶠ k in U, |∫ σ, X.placed k σ * Y.placed k σ * Z.placed k σ ∂ν.toMeasure| ≤
      C^3 * (X.bound * Y.bound * Z.bound) := by
  have hyx : 10*(Y.size+X.size) < dist Y.point X.point := by rw [add_comm,dist_comm]; exact hxy
  have hzx : 10*(Z.size+X.size) < dist Z.point X.point := by rw [add_comm,dist_comm]; exact hxz
  have hzy : 10*(Z.size+Y.size) < dist Z.point Y.point := by rw [add_comm,dist_comm]; exact hyz
  have hh : Apart ![X,Y,Z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hxy | exact hyx | exact hxz | exact hzx | exact hyz | exact hzy
  have ht := scalar hh hc hC
  simp only [product,boxWord,Fin.prod_univ_three] at ht
  exact ht

end Box

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end
