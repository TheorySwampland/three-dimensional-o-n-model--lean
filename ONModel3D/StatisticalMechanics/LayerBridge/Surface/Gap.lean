module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Shift
public import ONModel3D.StatisticalMechanics.LayerBridge.Local

/-! The conditional log density for a slab with free lateral sides.
The middle row is taken from the first configuration. The two endpoints
are taken from the second one, os/vector/surface.md, lines 12–24, 44–64.
Here r counts the intermediate rows on each side, so the spacing is r+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain Prism Separation PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {β : ℝ} {r : ℕ} {t : ℤ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

def middleLog (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) : ℝ :=
  Real.log (bridge (spin N B hβ) r
    (rowAt k B t τ, rowAt k B (t+1+r) σ, rowAt k B (t+(2*r:ℕ)+2) τ))

def gap (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) : ℝ :=
  middleLog k B hβ r t σ σ - middleLog k B hβ r t σ τ

def charge (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, ∫ τ, gap k B hβ r t σ τ ∂ν.toMeasure ∂μ.toMeasure

theorem continuous_middleLog (N : ℕ+) (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β)
    (r : ℕ) (t : ℤ) : Continuous (Function.uncurry (middleLog (N := N) k B hβ r t)) := by
  let A := spin N B hβ
  exact ((bridge A r).continuous.log (fun p => (bridge_pos A r p).ne')).comp
    (((continuous_rowAt k B t).comp continuous_snd).prodMk
      (((continuous_rowAt k B (t+1+r)).comp continuous_fst).prodMk
        ((continuous_rowAt k B (t+(2*r:ℕ)+2)).comp continuous_snd)))

theorem continuous_gap (N : ℕ+) (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β)
    (r : ℕ) (t : ℤ) : Continuous (Function.uncurry (gap (N := N) k B hβ r t)) := by
  have hc := continuous_middleLog N k B hβ r t
  exact (hc.comp (continuous_fst.prodMk continuous_fst)).sub hc

theorem middleLog_eq (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) :
    middleLog k B hβ r t σ τ =
      logPower B hβ r (shift (Pi.single k t) τ) (shift (Pi.single k (t+1+r)) σ) +
      logPower B hβ r (shift (Pi.single k (t+(2*r:ℕ)+2)) τ) (shift (Pi.single k (t+1+r)) σ) -
      logPower B hβ (2*r+1) (shift (Pi.single k t) τ) (shift (Pi.single k (t+(2*r:ℕ)+2)) τ) := by
  rw [middleLog,bridge_apply,Real.log_div (mul_pos (power_pos _ _ _ _) (power_pos _ _ _ _)).ne'
    (power_pos _ _ _ _).ne',Real.log_mul (power_pos _ _ _ _).ne' (power_pos _ _ _ _).ne']
  have he (s : ℤ) (ω : SpinConfiguration N) : rowAt k B s ω =
      fun i : ↥B => shift (Pi.single k s) ω i.val := by
    funext i
    exact congrArg ω (add_comm i.val (Pi.single k s))
  simp only [logPower,he]

theorem gap_move (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (x : Site) (σ τ : SpinConfiguration N) :
    gap k (move x B) hβ r t σ τ = gap k B hβ r t (shift x σ) (shift x τ) := by
  have hs (a : Site) (σ : SpinConfiguration N) : shift x (shift a σ) = shift a (shift x σ) := by
    funext i
    simp only [shift,← add_assoc,add_comm x a]
  simp only [gap,middleLog_eq,logPower_move,hs]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
