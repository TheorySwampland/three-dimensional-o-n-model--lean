module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
import Mathlib.Tactic.Ring

/-! A separated word transforms at the dimension of each
individual insertion. Test the identity on actual site samples,
allowing shared translations and cubic symmetries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol Table sites sites_limit)
open Stress.Fixed (Observable)
open Critical NonGaussian

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) {d : ℝ} {g : Point 2 → Point 2} {k : Point 2 → ℝ}

def dimension (d : ℝ) : Symbol → ℝ
  | none => 3
  | some _ => 3-d

def scales (d : ℝ) (k : Point 2 → ℝ) (v : Fin m → Symbol) (z : Config 2 m) :=
  ∏ i, k (z i) ^ dimension d (v i)

def Transforms (d : ℝ) (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop :=
  ∀ {m : ℕ} (v : Fin m → Symbol) {z : Config 2 m}, Function.Injective z →
    (∀ i, 0 < k (z i)) → A.H _ v z = scales d k v z * A.H _ v (g ∘ z)

variable (ht : Tendsto t u atTop)
include ht

theorem transforms_iff (hg : Set.InjOn g {x | 0 < k x}) :
    Transforms A d g k ↔ ∀ {m : ℕ} (v : Fin m → Symbol) {z : Config 2 m},
      Function.Injective z → (∀ i, 0 < k (z i)) →
      Tendsto (fun i => Mixed.product ν (Mixed.slots ν t X v) i (sites t i ∘ z) -
        scales d k v z * Mixed.product ν (Mixed.slots ν t X v) i (sites t i ∘ g ∘ z))
        u (𝓝 0) := by
  have hl {m : ℕ} (v : Fin m → Symbol) {z : Config 2 m} (hz : Function.Injective z)
      (hk : ∀ i, 0 < k (z i)) :
      Tendsto (fun i => Mixed.product ν (Mixed.slots ν t X v) i (sites t i ∘ z) -
        scales d k v z * Mixed.product ν (Mixed.slots ν t X v) i (sites t i ∘ g ∘ z))
        u (𝓝 (A.H _ v z - scales d k v z * A.H _ v (g ∘ z))) := by
    have hi : Function.Injective (g ∘ z) := fun i j h => hz (hg (hk i) (hk j) h)
    exact ((A.read v).moving hz (sites_limit ht z)).sub
      (((A.read v).moving hi (sites_limit ht (g ∘ z))).const_mul _)
  constructor
  · intro h m v z hz hk
    simpa only [h v hz hk, sub_self] using hl v hz hk
  intro h m v z hz hk
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl v hz hk) (h v hz hk))

variable (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)

include hν hx

theorem translates (x : Point 2) : Transforms A d (x + ·) (fun _ => 1) := by
  intro m v z hz _
  simpa only [scales, Real.one_rpow, Finset.prod_const_one, one_mul] using!
    (A.translate ht hν hx v hz x).symm

theorem cubes (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    Transforms A d (Mixed.cube p b) (fun _ => 1) := by
  intro m v z hz _
  simpa only [scales, Real.one_rpow, Finset.prod_const_one, one_mul] using
    (A.cubic ht hν hx v hz p b).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
