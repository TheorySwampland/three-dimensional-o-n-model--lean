module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Mark
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Grid
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Replace

/-! The support of the new law controls both radii at each later node
and makes the gain integrable for any real field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

variable [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
variable {j : Fin (2*n)}

theorem support (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n) :
    Balance.Support (2*C G.β t) (R G.β t) (law G v t n) := by
  have hg := (valid r hv hn).good (C G.β t ^ 2)
  exact ⟨hg.mono fun _ hw a => (hw.1 a).trans (by linarith only [r.center]),
    hg.mono fun _ hw => hw.2⟩

theorem radius (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hj : j ∈ Ito.later n) :
    ∀ᵐ ω ∂law G v t n, ∀ i : Side E,
      Damage.radius G (Ito.time (b t) n j.val) i (now ω j.val) ∈ Set.Icc (1/2:ℝ) 2 := by
  filter_upwards [(support r hv hn).ae] with ω hω
  have hz := Balance.snapshot_mem hω j.isLt.le
  exact r.window.box G (Ito.time_mem r.time hn hj).1 hz.1 hz.2

theorem integrable_gain (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hj : j ∈ Ito.later n) (a : E → ℝ) :
    Integrable (fun ω => G.gain a (Ito.time (b t) n j.val) (now ω j.val)) (law G v t n) := by
  have := probability r hv hn
  have hs := (Ito.time_mem r.time hn hj).1
  exact Slope.integrable_gain r.window G a (support r hv hn) (r.window.pos hs) hs.2 j.isLt.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
