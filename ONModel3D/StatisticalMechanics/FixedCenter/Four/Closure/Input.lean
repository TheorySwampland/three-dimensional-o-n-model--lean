module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Result

/-! Powers and finite comparison in the last section of centerstep/move.md.
The three transfers each contribute four times the slack after doubling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure

open Filter
open Large (action prismMap uniform side torusGain)
open Large.Plane (familyRatio)
open Large.Charge (pairFamily)
open Five.Closure (q p slack scale)

variable {N : ℕ+}

def power : ℝ := 0.5002
def width : ℝ := 0.25005
def gain : ℝ := (1 + 12 * slack) * p / 4

theorem gain_pos : 0 < gain := by norm_num [gain, slack, p, q]
theorem gain_lt : gain < width := by norm_num [gain, width, slack, p, q]
theorem width_pos : 0 < width := gain_pos.trans gain_lt
theorem width_lt : width < 1 := by norm_num [width]
theorem power_gt : 0 < power - 2 * width := by norm_num [width, power]

/-- Compare the distinguished tilt to the simultaneous four-plane rotation. -/
def Comparison (β : ℝ) (i j : Fin N) (hN : 8 ≤ N.val) : Prop :=
  ∃ C > (0:ℝ), ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t < t₀ → ∀ l : ℕ, scale l t ≤ 1 →
    ∀ᶠ k in atTop, ∀ᶠ a in atTop,
      let n := side a
      let M := side k
      let P := prismMap n M
      let w := scale l t
      16*p*4^l * torusGain β P i j (fun e => t * uniform e) ≤
        Real.log (familyRatio (pairFamily 4 (N := N) hN) Prod.fst (Large.target P)
          (fun _ => β) (action β P) fun _ e => w * uniform e) +
        12*slack * torusGain β P i j (fun e => w * uniform e) + C*t^power*(n * M^2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure
end
