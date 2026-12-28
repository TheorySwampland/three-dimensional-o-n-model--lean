module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.EstimateState

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Local magnetic limits at and below the stress dimension. The inserted
kernel only supplies the values on one mixed slot. Its regularity and
its dilation law need not be assumed here. -/

open NonGaussian Fixed Fixed.Construction Scaling
open QFTInfra.Field.CorrelationFunction
open Stress.Visible.Spin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p q ε : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {Z : Gap.Local c n} {x : Space G Δ}

def Identifies (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (c : Part) (x : Space G Δ) : Prop :=
  x ∈ Primary G Δ 3 ∧ Sector c x ∧
    ∃ T, Covariant (angles hc hb 3) T ∧ component c T = x ∧
      ∀ j (f : Raw), (∑ i, ⟪(T i j).val,K₀ G Δ i f⟫_ℝ) = 0

theorem finite_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (hc : G.IsConformal (fun _ => Δ)) (p : ℝ) :
    FiniteDimensional ℝ (Band G Δ p) := by
  apply Fixed.Construction.Visible.Volume.finite_of_estimate hc (boundedOrbit hν hS h hG hc)
  obtain ⟨C,hC,he⟩ := Fixed.Construction.Visible.Endpoint.estimate hν hS h ht
  refine ⟨C,hC,?_⟩
  intro k a b
  simp only [pairing_eq hG]
  exact he k a b

theorem identifies_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (hc : G.IsConformal (fun _ => Δ))
    (hg : Gain K Δ q) (hq : 2 < q)
    (hn : Tendsto n atTop atTop) (hz : Z.Presents ν z F 1)
    (hv : Visible G F Δ p c x) (hp : p ≤ 3) :
    Identifies hc (boundedOrbit hν hS h hG hc) c x := by
  have hb := boundedOrbit hν hS h hG hc
  have hs := sector_of_local hv hc hν hn hz
  have hf := finite_of_scaling hν hS h ht hG hc 3
  have hx := hs.primary hc hb hf (hg.magnetic hG) hq hv.mem hp
  exact ⟨hx,hs,hs.tensor hc hb hx⟩

theorem identifies_of_sphere (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hg : Gain K Δ q) (hq : 2 < q)
    (hn : Tendsto n atTop atTop) (hz : Z.Presents ν z F 1)
    (hs : SphereBound (magneticExtension K) F Δ p c) (hp : p ≤ 3) :
    ∃! v, Visible (magneticExtension K) F Δ p c v ∧
      Identifies (magneticExtension_conformal hν hS h)
        (boundedOrbit hν hS h (fun m l y _ => congrFun (magneticExtension_spin K m l) y)
          (magneticExtension_conformal hν hS h)) c v ∧
      (p < 3 → v = 0) := by
  have hc := magneticExtension_conformal hν hS h
  have hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      magneticExtension K m (.inl ∘ l) x = K m l x :=
    fun m l x _ => congrFun (magneticExtension_spin K m l) x
  have hb := boundedOrbit hν hS h hG hc
  obtain ⟨v,hv,hu⟩ := hs.visible hc hb
  have hi := identifies_of_visible hν hS h ht hG hc hg hq hn hz hv hp
  exact ⟨v,⟨hv,hi,fun hlt => zero_below hc hb hv.mem hlt hi.1.1⟩,fun w hw => hu w hw.1⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
