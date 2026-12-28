module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Tail

/-! A shared polynomial and exponential rate for the clipping
errors and the error at an inserted point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {h : ℕ → ℝ} {A a D q E R H : ℝ} {n m r L : ℕ}

def jointCoefficient (k : ℕ) (W : Grid.Window) (D : ℝ) : ℝ :=
  max (2 * (clipCoefficient k W * D)) (gainPrice k W (insertionPrice k W * D))

theorem jointCoefficient_pos (k : ℕ) (hD : 0 ≤ D) : 0 < jointCoefficient k W D :=
  (gainPrice_pos k W (mul_nonneg (insertionPrice_pos _ _).le hD)).trans_le
    (le_max_right _ _)

theorem pair_estimates (hν : IsFreeBoundaryState betaChi ν)
    (hs : N.Scheduled h A n m) (hA : 0 ≤ A) (he : Function.Even W.value)
    (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hrp : Chain.Report.Schedule ν W N.k R H L)
    (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hE : Real.sqrt E ≤ D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m))))
    (hL : Real.exp (-(L:ℝ)) ≤ D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m))))
    (h₀ : N.InputAt W ν r L
      (D * Mesh.depth A (h m) ^ q * Real.exp (-(a * Mesh.depth A (h m)))) E)
    (hx : N.SingleBudget W ν false (Mesh.depth A (h n)) E)
    (hy : N.SingleBudget W ν true (Mesh.depth A (h m)) E) :
    let M := Mesh.depth A (h m)
    let C := jointCoefficient N.k W D
    N.ClipSmall W ν false (Mesh.depth A (h n)) (a/2) C (q + 37) M ∧
    N.ClipSmall W ν true M (a/2) C (q + 37) M ∧
    N.WallSmall W ν r (a/2) C (q + 37) M := by
  have hm := hs.one hA
  have hn := Mesh.depth_one hA (hs.adjacent.fine.trans_le hs.adjacent.decrease)
    hs.adjacent.coarse
  have hw := N.wallSmall_of_inputs W hν hs.comparable he hr hr' hm
    (hs.depth_upper hA) hrp hp hexp hcount ha hD hq hE hL h₀
  have hh := N.single_of_budget W hν hn (hs.depth_upper hA false) hm hx hE
  have ht := N.single_of_budget W hν hm (hs.depth_upper hA true) hm hy hE
  have hclip : 0 ≤ 2 * (clipCoefficient N.k W * D) :=
    mul_nonneg zero_le_two (mul_nonneg (clipCoefficient_pos W N.k).le hD)
  have hwall := (gainPrice_pos N.k W (mul_nonneg (insertionPrice_pos N.k W).le hD)).le
  exact ⟨hh.mono hm hclip (by linarith) (le_max_left _ _) (by linarith),
    ht.mono hm hclip (by linarith) (le_max_left _ _) (by linarith),
    hw.mono hm hwall le_rfl (le_max_right _ _) le_rfl⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
