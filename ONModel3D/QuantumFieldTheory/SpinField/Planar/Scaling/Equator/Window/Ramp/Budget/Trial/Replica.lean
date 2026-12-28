module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Shift

/-! A joint Gaussian and magnetic table is the fixed-moment limit
of finite, independent two-bit readouts on the same spins. Each
finite polynomial estimate therefore transfers with its own constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A : Finset Tag}
    {f : Channel.Field → ℝ}

theorem moments (hf : Continuous f) (c : ∀ n : ℕ, Copies X D n)
    (hc : ∀ n, Disjoint A (c n).labels) (k : ℕ) :
    Tendsto (fun n => ∫ y, (∫ σ, f σ * Signs.product (A ∪ (c n).labels) y σ
      ∂μ.toMeasure) ^ k ∂bits) atTop
      (𝓝 (∫ p, (∫ σ, f σ * Signs.product A p.2 σ * gaussian X D p.1 σ
        ∂μ.toMeasure)^k ∂referenceLaw)) := by
  let g := fun ω : Fin k → Channel.Field => (∏ i, f (ω i)) *
    (∫ y, ∏ i, Signs.product A y (ω i) ∂bits)
  have hg : Continuous g := (continuous_finsetProd _ fun i _ =>
    hf.comp (continuous_apply i)).mul (continuous_factor A k)
  rw [(joint_moment μ X D A hf k).2]
  refine (packet_integral μ X D hg).congr fun n => ?_
  rw [(sign_moment μ _ hf k).2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only [g]
  rw [copy_factor (c n) (hc n),mul_assoc]
  rfl

theorem transfer {a b : ℝ} {r : ℕ}
    (hf : Continuous f) (c : ∀ n : ℕ, Copies X D n)
    (hc : ∀ n, Disjoint A (c n).labels)
    (h : ∀ᶠ n in atTop, Signs.Power r
      (fun y => Signs.polynomial μ (A ∪ (c n).labels) f a y ^ 2) b) :
    (∫⁻ p, ENNReal.ofReal (Joint.raw μ X D A f a p ^ 2) ^ (2 ^ r) ∂referenceLaw) ≤
      ENNReal.ofReal b ^ (2 ^ r) :=
  shift (u := fun n y => ∫ σ, f σ * Signs.product (A ∪ (c n).labels) y σ ∂μ.toMeasure)
    (v := fun p => ∫ σ, f σ * Signs.product A p.2 σ * gaussian X D p.1 σ ∂μ.toMeasure)
    (fun n k => (sign_moment μ (A ∪ (c n).labels) hf k).1) (fun k => (joint_moment μ X D A hf k).1)
    (moments hf c hc) (a := a) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
