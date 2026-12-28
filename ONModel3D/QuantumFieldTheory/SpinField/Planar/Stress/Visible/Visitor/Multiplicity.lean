module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Bare

/-!
# Projection onto the reference tensor

The same spectral gap above three works for both probe components.
A finite magnetic prefix gives visibility on a common subsequence.
Orthogonal projection then reduces identification to vanishing of
the neutral complement of the reference tensor.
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

open Stress.Visible.Spin
open Insertion.Radial.Mirror
open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {U : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B q δ : ℝ}

/-- A second neutral orthogonal tensor in the primary space vanishes. -/
def Multiplicity (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (W J : Stress.Visible.Spin.Family (Primary (magneticExtension K) Δ 3)),
    Stress.Visible.Spin.Covariant (angles hc hb 3) W →
    values W = WardFlux.Single.tensor K Δ (Shear.bareUnit Δ) →
    Stress.Visible.Spin.Covariant (angles hc hb 3) J → Orthogonal J W →
    (∀ a b, Neutral (J a b).val) → ∀ a b, J a b = 0

theorem strict_gain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) : ∃ q : ℝ, 2 < q ∧ Gain K Δ q := by
  have hd := Shell.detects hν ht
  obtain ⟨ε,hε,hε',hm⟩ := Fold.strict hν ht hd
  exact ⟨2+ε,by linarith,gain_of_detection hν hS h ht hd hε hε'
    (hs.approximation hν ht) hm⟩

theorem Multiplicity.presents_of_neutral (hM : Multiplicity K Δ)
    (hN : ∀ W : Stress.Visible.Spin.Family (Primary (magneticExtension K) Δ 3),
      values W = WardFlux.Single.tensor K Δ (Shear.bareUnit Δ) → Neutral (Mirror.component c W))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hg : Gain K Δ q) (hq : 2 < q)
    (hδ : GapAbove (magneticExtension K) Δ δ) (hp : p ≤ 3+δ)
    (hn : Tendsto n atTop atTop) (hz : V.Presents ν z G 1)
    (hs : SphereBound (magneticExtension K) G Δ p c) :
    ∃ a : ℝ, V.Presents ν z (bareProbe K Δ) a := by
  have hc := magneticExtension_conformal hν hS h
  have hk : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      magneticExtension K m (.inl ∘ l) x = K m l x :=
    fun m l x _ => congrFun (magneticExtension_spin K m l) x
  have hb := boundedOrbit hν hS h hk hc
  have hf := finite_of_scaling hν hS h ht hk hc 3
  obtain ⟨v,hv,_⟩ := hs.visible hc hb
  have hi := hδ.identifies hc hb hf (hg.magnetic hk) hq hν hn hz hv hp
  obtain ⟨T,hT,he,_⟩ := hi.2.2
  obtain ⟨W,hW,hval⟩ := reference hν hS h hc hb
    (WardFlux.Single.weak_tensor hν hS h (Shear.bareUnit Δ))
  have hne : Neutral (Mirror.component c T) := by
    rw [he]
    exact neutral_of_local hv hc hν hn hz
  let d := Mirror.projection T W
  have he₀ : residual T W d = 0 := by
    have ht' : Neutral (Mirror.component c (residual T W d)) := by
      rw [residual_component]
      exact hne.sub (hN W hval) d
    have hr := residual_covariant hT hW d
    have hz' := hM hc hb W _ hW hval hr (residual_orthogonal hT hW)
      (neutral_entries hc hb hr ht')
    exact funext fun i => funext fun j => hz' i j
  have he' : Mirror.component c (residual T W d) = 0 := by
    rw [he₀]
    cases c <;> simp [Mirror.component]
  rw [residual_component,he] at he'
  exact ⟨d,hv.presents (reference_visible hν hS h hval c) hc hb (sub_eq_zero.mp he') hz⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
