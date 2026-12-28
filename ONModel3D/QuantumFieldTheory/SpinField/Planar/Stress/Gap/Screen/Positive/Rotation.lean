module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Magnet
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation

/-! An infinitesimal sitewise rotation relates both components of the external field to the current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open LeeYang (projection continuous_projection mean)

variable (x y : E → V) (J : E → ℝ) (a b : V → ℝ)

theorem local_ward (φ : V → ℝ) :
    (∑ i, φ i * a i * M x y J a b 1 i) =
      -mean (action x y J a b) (Capacity.current x y J 0 1 φ) +
        ∑ i, φ i * b i * M x y J a b 0 i := by
  let c := Capacity.current (N := 2) x y J 0 1 φ
  let p := projection (N := 2) (fun i => φ i * a i) 1
  let q := projection (N := 2) (fun i => φ i * b i) 0
  have hc : Continuous c := Capacity.continuous_current _ _ _ _ _ _
  have hp : Continuous p := continuous_projection _ _
  have hq : Continuous q := continuous_projection _ _
  have hd : Capacity.Changes 0 1 φ (action x y J a b) (fun σ => -c σ + -p σ + q σ) := by
    intro t σ
    have e := Capacity.changes_exchange (N := 2) x y J 0 1 φ t σ
    have f := Capacity.changes_transverse (N := 2) (a := 0) (j := 1) (by decide) φ a t σ
    have g := Capacity.changes_projection (N := 2) (a := 0) (j := 1) (by decide) φ b t σ
    exact (e.add f).add g

  have hH := continuous_action x y J a b
  have h₀ : Continuous (fun σ => -c σ + -p σ + q σ) := (hc.neg.add hp.neg).add hq
  have h := Capacity.mean_derivative_zero hH h₀ hd
  have hn : Continuous (fun σ => -c σ + -p σ) := hc.neg.add hp.neg
  have hc' : Continuous (fun σ => -c σ) := hc.neg
  have hp' : Continuous (fun σ => -p σ) := hp.neg
  rw [Capacity.mean_add _ hn hq hH, Capacity.mean_add _ hc' hp' hH,
    Capacity.mean_neg, Capacity.mean_neg] at h
  have h₁ : mean (action x y J a b) p = ∑ i, φ i * a i * M x y J a b 1 i :=
    projection_mean x y J a b (fun i => φ i * a i) 1
  have h₂ : mean (action x y J a b) q = ∑ i, φ i * b i * M x y J a b 0 i :=
    projection_mean x y J a b (fun i => φ i * b i) 0
  rw [← h₁, ← h₂]
  change _ = -mean (action x y J a b) c + _
  linarith

theorem global_ward :
    (∑ i, a i * M x y J a b 1 i) = ∑ i, b i * M x y J a b 0 i := by
  have hz : Capacity.current (N := 2) x y J 0 1 1 = fun _ => 0 := by
    funext σ
    simp [Capacity.current]
  simpa only [Pi.one_apply, one_mul, hz, Capacity.mean_const (continuous_action x y J a b),
    neg_zero, zero_add] using local_ward x y J a b 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
