module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Step
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Power

/-! The finite-volume comparison used in the five-plane argument, centerstep/center.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (action prismMap uniform rate side prismGain torusGain)
open Large.Plane (localRatio familyRatio)
open Large.Charge (pairFamily)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The two successive Hölder comparisons use the factor q each. -/
def q : ℝ := 1.00001
def p := q * q
def slack : ℝ := 1 / 10^7
def power : ℝ := 0.40005
def width : ℝ := 0.20001
def gain : ℝ := (1 + 16*slack)*p/5
def scale (l : ℕ) (t : ℝ) := 2^l * (2*p*t)

theorem q_gt : 1 < q := by norm_num [q]
theorem p_gt : 1 < p := by unfold p; nlinarith [q_gt]
theorem gain_pos : 0 < gain := by norm_num [gain,slack,p,q]
theorem gain_lt : gain < width := by norm_num [gain,width,slack,p,q]
theorem width_pos : 0 < width := gain_pos.trans gain_lt
theorem width_lt : width < 1 := by norm_num [width]
theorem power_gt : 0 < power - 2*width := by norm_num [width,power]

/-- Before merging five simultaneous rotations and passing to the height limit. -/
def Comparison (β : ℝ) (i j : Fin N) (hN : 10 ≤ N.val) : Prop :=
  ∃ C > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t < t₀ → ∀ l : ℕ, scale l t ≤ 1 →
    ∀ᶠ k in atTop, ∀ᶠ a in atTop,
      let n := side a
      let M := side k
      let P := prismMap n M
      let w := scale l t
      20*p*4^l * torusGain β P i j (fun e => t * uniform e) ≤
        Real.log (familyRatio (pairFamily 5 (N := N) hN) Prod.fst (Large.target P)
          (fun _ => β) (action β P) fun _ e => w * uniform e) +
        16*slack * torusGain β P i j (fun e => w * uniform e) + C*t^power*(n * M^2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure
end
