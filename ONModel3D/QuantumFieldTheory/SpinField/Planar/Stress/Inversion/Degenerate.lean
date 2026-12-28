module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Velocity

/-! A vanishing coefficient makes the split tensor zero. This case is
separate from the angular argument, which uses division by that
coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Permutes Smooth)
open Splitting (head_symmetric_of_polarized symmetricPart symmetricPart_symm)
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem zero_charge_split
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) (hd : charge Δ B = 0)
    {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) {x : Point 2} {y : Config 2 n}
    (hx : Function.Injective (Fin.cons x y)) (A : Tensor) :
    G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) = 0 := by
  rw [← head_symmetric_of_polarized hg hx]
  have hz := hs _ l y x hx (symmetricPart A) (symmetricPart_symm A)
  refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [splitStress_eq G Δ B hh, hd, zero_mul]

theorem magnetic_of_zero_charge
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x) (he : Permutes G)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) (hd : charge Δ B = 0) :
    ∀ n l (x : Config 2 n), Function.Injective x → G n l x = magneticExtension K n l x := by
  apply Splitting.induction (fun n l => ∀ x : Config 2 n, Function.Injective x →
    G n l x = magneticExtension K n l x)
  · intro n l x hx
    rw [magneticExtension_spin]
    exact hm _ _ _ hx
  · intro n l π ih x hx
    rw [← he _ _ _ hx π, ← hc.permutation _ _ _ hx π]
    exact ih _ (hx.comp π.injective)
  · intro n l A _ x hx
    have ht : (Fin.cons (.inr A) l : Fin (n + 1) → Fin 2 ⊕ Tensor) 0 = .inr A :=
      Fin.cons_zero _ _
    rw [magneticExtension_tensor K ht, Pi.zero_apply]
    rw [← Fin.cons_self_tail x] at hx ⊢
    exact zero_charge_split hg hs hd l hx A

/-- The magnetic angular condition implies covariance and conservation
even when the point-splitting parameter is zero. -/
theorem conformal_of_highModes
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (ha : HighModes K) :
    G.IsConformal (fun _ => Δ) := by
  by_cases hd : charge Δ B = 0
  · have hmag := magneticExtension_conformal hν hS h
    have heq := magnetic_of_zero_charge hmag hm he hg hs hd
    apply isConformal_of_polarized hc he hr _ hg
    intro n l x hx
    rw [heq n l x hx]
    constructor
    · intro Q b r hQ hr'
      exact (heq _ _ _ ((StressTensor.Primary.move_injective hQ b hr').comp hx)).trans
        ((hmag.primary n l x hx).1 Q b r hQ hr')
    · intro hn
      rw [heq _ _ _ (Insertion.Radial.inv_injective.comp hx)]
      exact (hmag.primary n l x hx).2 hn
  exact isConformal_of_modes hν hS h hm hc he hr hg hs hd ha

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
