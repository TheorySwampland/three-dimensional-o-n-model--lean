module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Box

/-! Exact mass of the box weight with the normalized second-difference filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

def size (M : ℕ) := (2 * Real.pi)^3 * (M : ℝ)^2

theorem size_pos (hM : 0 < M) : 0 < size M := by unfold size; positivity

theorem integral_sheet (M : ℕ) : ∫ k in zone, sheet M k = size M := by
  refine (integral_weight_one (shape M)).trans ?_
  simp [shape,size,Fin.prod_univ_succ]
  ring

theorem integral_sheet_slow (M : ℕ) (hm : 0 < m) :
    ∫ k in zone, sheet M k * slow m (k 0) = size M := by
  let f : Fin 3 → ℝ → ℝ := ![slow m,mode M,mode M]
  have he (k : Stiffness.Momentum) : sheet M k * slow m (k 0) = ∏ i, f i (k i) := by
    have h₁ (t : ℝ) : mode 1 t = 1 := by simp [mode,edge]
    simp [sheet,Stiffness.Spectrum.weight,shape,f,Fin.prod_univ_succ,h₁]
    ring
  simp_rw [he]
  refine (Stiffness.Spectrum.integral_product f).trans ?_
  simp [f,Fin.prod_univ_succ,integral_slow hm,integral_mode,size]
  ring

theorem integrable_packet (hK : ∀ x, K (-x) = K x) (hF : HasSymbol K 0 F)
    (a : ℕ →₀ ℝ) (M : ℕ) :
    IntegrableOn (fun k => sheet M k * (wave a (k 0) * (F k).re)) zone := by
  have hi := Stiffness.Spectrum.integrable_weight (reads_series hK (reads_direct hF) a).integrable (shape M)
  have hr : Integrable (fun k =>
      ((sheet M k : ℂ) * ((wave a (k 0) : ℂ) * F k)).re) (volume.restrict zone) := hi.re
  simp only [Complex.re_ofReal_mul] at hr
  exact hr

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
