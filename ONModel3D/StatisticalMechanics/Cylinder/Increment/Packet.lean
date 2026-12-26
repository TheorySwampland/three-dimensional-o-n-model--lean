module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Local
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Box
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Plane
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PureTwoPoint

/-! The horizontal window in the infinite lattice, with the disconnected spin contribution removed. -/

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

def tile (i : Grid M) := site 0 i.1.val i.2.val

def lag (n : ℕ) : Site := Pi.single 0 (n : ℤ)

def sliceEval (K : Site → ℝ) (a : ℕ →₀ ℝ) (x : Site) :=
  form (fun n => K (x + lag n)) a

def packet (K : Site → ℝ) (M : ℕ) (a : ℕ →₀ ℝ) :=
  (∑ i : Grid M, ∑ j : Grid M, sliceEval K a (tile j - tile i)) / (M : ℝ)^2

def connected (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :=
  spinTwoPoint ν x - ‖magnetization ν‖^2

theorem lag_site (i j : Grid M) (n : ℕ) :
    tile j - tile i + lag n =
      site n ((j.1.val : ℤ) - i.1.val) ((j.2.val : ℤ) - i.2.val) := by
  funext k
  fin_cases k <;> simp [tile,site,lag]

theorem place_sub (L : ℕ+) (i j : Grid M) :
    place L j - place L i =
      (![((j.1.val : ℤ) - i.1.val : ℤ), ((j.2.val : ℤ) - i.2.val : ℤ)] : Square L) := by
  funext k
  fin_cases k <;> simp [place]

theorem packet_limit (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (M : ℕ) (a : ℕ →₀ ℝ) :
    Tendsto (fun L => window N β (place (M := M) L) a) widths
      (𝓝 (packet (spinTwoPoint ν) M a)) := by
  simp only [window,card_grid,Nat.cast_pow,packet]
  refine Tendsto.div_const (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ?_) _
  simp only [read_eq,form_eq,sliceEval,place_sub,lag_site]
  exact tendsto_finsetSum _ fun n _ => (corr_wide hN hβ hν _ _ n).const_mul _

theorem connected_even (hν : IsTranslationInvariant ν) (x : Site) :
    connected ν (-x) = connected ν x := by
  simp only [connected,spinTwoPoint_neg hν]

theorem connected_test (ν : ProbabilityMeasure (SpinConfiguration N)) (m M : ℕ) :
    packet (connected ν) M (test m) = packet (spinTwoPoint ν) M (test m) := by
  unfold packet
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sliceEval,form_test,form_diff,connected]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
