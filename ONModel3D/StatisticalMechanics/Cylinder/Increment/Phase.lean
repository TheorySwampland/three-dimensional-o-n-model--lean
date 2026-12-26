module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Packet

/-! Inserting finite cosine series in lattice Fourier inversion by symmetrically shifting the time argument. -/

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

open Stiffness.Ward (reads_of_symbol phase_zero wave_single)

theorem reads_direct (hF : HasSymbol K 0 F) : Reads K F := by
  simpa only [phase_zero,one_mul] using reads_of_symbol hF

theorem phase_pair (m : ℕ) (k : Stiffness.Momentum) :
    Stiffness.Ward.wave (lag m) k + Stiffness.Ward.wave (-lag m) k =
      2 * Real.cos (m*k 0) := by
  rw [lag,← Pi.single_neg,wave_single,wave_single,Complex.ofReal_cos,Complex.two_cos]
  push_cast
  ring_nf

theorem reads_cos (hF : Reads K F) (m : ℕ) :
    Reads (fun x => (K (x+lag m)+K (x-lag m))/2)
      (fun k => (Real.cos (m*k 0) : ℂ) * F k) := by
  refine (((hF.shift (lag m)).add (hF.shift (-lag m))).smul (1/2)).of_eq
    (fun x => by rw [sub_eq_add_neg]; ring) fun k => ?_
  rw [← add_mul,phase_pair]
  push_cast
  ring

def balanced (K : Site → ℝ) (a : ℕ →₀ ℝ) (x : Site) :=
  (sliceEval K a x + sliceEval K a (-x))/2

theorem reads_series (hK : ∀ x, K (-x) = K x) (hF : Reads K F) (a : ℕ →₀ ℝ) :
    Reads (balanced K a) (fun k => (wave a (k 0) : ℂ) * F k) := by
  refine (Reads.sum a.support fun m => (reads_cos hF m).smul (a m)).of_eq ?_ ?_
  · intro x
    simp only [balanced,sliceEval,form_eq,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -x+lag i = -(x-lag i) by abel,hK]
    ring
  · intro k
    rw [wave_eq,form_eq,Complex.ofReal_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
