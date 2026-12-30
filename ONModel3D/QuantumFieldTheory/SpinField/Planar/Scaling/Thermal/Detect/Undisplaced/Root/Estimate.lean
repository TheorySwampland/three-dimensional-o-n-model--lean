module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Input

/-! Clipping and insertion are small on the wall of a paired grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {h : ℕ → ℝ} {A a D q E R H : ℝ} {n m r L : ℕ}

theorem pair_estimates (hν : Row β ν)
    (hs : N.Scheduled h A n m) (hA : 0 ≤ A) (he : Function.Even W.value)
    (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hrp : Chain.Report.Schedule β ν W N.k R H L)
    (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hE : Real.sqrt E ≤ D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m))))
    (hL : Real.exp (-(L:ℝ)) ≤ D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m))))
    (h₀ : (Nets.InputAt β N) W ν r L
      (D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m)))) E)
    (hx : N.SingleBudget W ν false (Mesh.depth A (h n)) E)
    (hy : N.SingleBudget W ν true (Mesh.depth A (h m)) E) :
    let M := Mesh.depth A (h m)
    let C := jointCoefficient N.k W D
    N.ClipSmall W ν false (Mesh.depth A (h n)) (a/2) C (q + 37) M ∧
    N.ClipSmall W ν true M (a/2) C (q + 37) M ∧
    (Nets.WallSmall β N) W ν r (a/2) C (q + 37) M := by
  have hm := hs.one hA
  have hn := Mesh.depth_one hA (hs.adjacent.fine.trans_le hs.adjacent.decrease)
    hs.adjacent.coarse
  have hw := (Nets.wallSmall_of_inputs N) W hν hs.comparable he hr hr' hm
    (hs.depth_upper hA) hrp hp hexp hcount ha hD hq hE hL h₀
  have hh := (Nets.single_of_budget N) W hν hn (hs.depth_upper hA false) hm hx hE
  have ht := (Nets.single_of_budget N) W hν hm (hs.depth_upper hA true) hm hy hE
  have hclip : 0 ≤ 2 * (clipCoefficient N.k W * D) :=
    mul_nonneg zero_le_two (mul_nonneg (clipCoefficient_pos W N.k).le hD)
  have hwall := (gainPrice_pos N.k W (mul_nonneg (insertionPrice_pos N.k W).le hD)).le
  exact ⟨hh.mono hm hclip (by linarith) (le_max_left _ _) (by linarith),
    ht.mono hm hclip (by linarith) (le_max_left _ _) (by linarith),
    hw.mono hm hwall le_rfl (le_max_right _ _) le_rfl⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
