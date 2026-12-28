module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds

/-!
# From one active contraction to the spherical energy estimate

The zeroth derivative uses the original local reading. Positive
derivatives use the tested finite-width packets. Beyond the degree
bound the derivatives are identically zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {Δ R p D : ℝ} {Z : Split} {n : ℕ → ℕ} {V : Local c n}

theorem Single.vanishes (h : Single Δ R (reading G c) Z)
    (hs : ∀ k : ℕ, 0 < k → Sampled ν z p Z k) (hp : 0 ≤ p)
    (hc : Compact.ProductControl ν D) (hD : 0 < D) (hz : SpinPrediction z) :
    Sphere.VanishesAbove G Δ p c := by
  intro k hk m l y hy
  have hk' : 0 < k := by exact_mod_cast hp.trans_lt hk
  rw [← actions_axis]
  exact h.actions_zero _ (by simpa only [List.length_replicate] using hs k hk')
    hc hD hz (by simpa only [List.length_replicate] using hk) l hy

theorem Single.estimates (h : Single Δ R (reading G c) Z)
    (hs : ∀ k : ℕ, 0 < k → Sampled ν z p Z k)
    (hν : IsFreeBoundaryState betaChi ν) (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hc : Compact.ProductControl ν D) (hD : 0 < D)
    (h₀ : Sphere.PlaneBound K p 0 (reading G c)) :
    Sphere.Estimates K G Δ p c := by
  intro k
  cases k with
  | zero => exact h₀
  | succ k => exact h.plane_bound (hs _ (Nat.succ_pos k)) hν hm hc hD 0

theorem Single.sphere_bound {S : LatticeFamily} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (h : Single Δ R (reading G c) Z) (hs : ∀ k : ℕ, 0 < k → Sampled ν z p Z k)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hm : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : 0 ≤ p) (hd : V.Degree p)
    (hG : V.Profile ν z G) :
    SphereBound (magneticExtension K) G Δ p c := by
  obtain ⟨D,hD,hc⟩ := Compact.productControl hν ht
  have hk := spinKernelLimit_of_conformal hν hS hm
  have ha : Sphere.Analytic G c := fun {_} l {_} hy => hG.analytic_target l hy
  have h₀ := Sphere.plane_zero hν hk (wall_of_twist hν ht) hn hd hG.presents
    (fun {_} l {_} hy => (hG.analytic_target l hy).continuousAt)
  exact Sphere.sphereBound_of_conformal hν hS hm ha
    (h.vanishes hs hp hc hD (spin_of_twist hν hS hm ht)) (h.estimates hs hν hk hc hD h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
