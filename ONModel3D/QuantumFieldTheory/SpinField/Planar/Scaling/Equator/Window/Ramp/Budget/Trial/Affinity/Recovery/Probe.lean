module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Read

/-! At a good record all sites seen by the test share one
representative. Flipping the remaining representatives therefore
does not change either argument of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState kernel kernel_nonneg kernel_support continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Stress.Fixed.Gap.Arm.Uncolored (flip reflect)
open Shift (Pair Test)

variable {Λ A B U V I O : Finset Site} {F : Pair}

def probe (Λ : Finset Site) (F : Pair) (w z : Circle) (a b : ↥Λ → Circle) :=
  F (lattice Λ (spin w a)) (lattice Λ (spin z b))

theorem continuous_turn (Λ : Finset Site) (w : Circle) :
    Continuous (fun a : ↥Λ → Circle => lattice Λ (spin w a)) :=
  (lattice_continuous Λ).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))

theorem probe_continuous (Λ : Finset Site) (w z : Circle) (h : Test U V F) :
    Continuous (probe Λ F w z).uncurry :=
  table_continuous (G := F) (f := fun a => lattice Λ (spin w a))
    (g := fun b => lattice Λ (spin z b)) h.continuous (continuous_turn Λ w) (continuous_turn Λ z)

variable {f : ↥Λ → ↥Λ} {i : ↥Λ}

private theorem fixed_site {D : Finset Site} (hf : ∀ k ∈ region Λ D, f k = i)
    (w : Circle) (a : ↥Λ → Circle) (r : ↥Λ → Bool) (hr : r i = true) :
    ∀ k ∈ region Λ D, spin w (flip f r a) k = spin w a k := by
  intro k hk
  simp only [spin,Stress.Fixed.Gap.Arm.Uncolored.flip,reflect,hf k hk,hr,ite_true]

theorem probe_left (w z : Circle) (h : Test U V F) (hu : U ⊆ Λ)
    (hf : ∀ k ∈ region Λ U, f k = i)
    (a b : ↥Λ → Circle) (r : ↥Λ → Bool) (hr : r i = true) :
    probe Λ F w z (flip f r a) b = probe Λ F w z a b :=
  sample_depends hu (h.left (lattice Λ (spin z b))) _ _ (fixed_site hf w a r hr)

theorem probe_right (w z : Circle) (h : Test U V F) (hv : V ⊆ Λ)
    (hf : ∀ k ∈ region Λ V, f k = i)
    (a b : ↥Λ → Circle) (r : ↥Λ → Bool) (hr : r i = true) :
    probe Λ F w z a (flip f r b) = probe Λ F w z a b :=
  sample_depends hv (h.right (lattice Λ (spin w a))) _ _ (fixed_site hf z b r hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
end
