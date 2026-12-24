module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Gram
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Slice
import Mathlib.Tactic.LinearCombination

/-! The symbol of the positive plane kernel. It combines the normal twist
symbol, the transverse spin symbol and a constant from the Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem wave_pair {d : ℕ} (i : Fin d) (k : Fin d → ℝ) :
    wave (Pi.single i 1) k + wave (-Pi.single i 1) k = 2 * Real.cos (k i) := by
  rw [← Pi.single_neg,wave_single,wave_single,Complex.ofReal_cos,Complex.two_cos]
  push_cast
  ring_nf

theorem Reads.of_eq {d : ℕ} {K L : (Fin d → ℤ) → ℝ} {F G : (Fin d → ℝ) → ℂ} (h : Reads K F)
    (hK : ∀ x, L x = K x) (hF : ∀ k, G k = F k) : Reads L G := by
  rwa [funext hK,funext hF]

/-- Second differences multiply the symbol by a cosine factor. -/
theorem Reads.difference {d : ℕ} {K : (Fin d → ℤ) → ℝ} {F : (Fin d → ℝ) → ℂ}
    (h : Reads K F) (i : Fin d) :
    Reads (fun x => 2 * K x - K (x + Pi.single i 1) - K (x - Pi.single i 1))
      (fun k => ((2 - 2 * Real.cos (k i) : ℝ) : ℂ) * F k) := by
  refine (((h.smul 2).sub (h.shift (Pi.single i 1))).sub (h.shift (-Pi.single i 1))).of_eq
    (fun x => by simp only [sub_eq_add_neg]) fun k => ?_
  have hw := wave_pair i k
  push_cast at hw ⊢
  linear_combination F k * hw

/-- The factor from the contact terms and from the spin rotation. -/
def background (c : Fin 2 → ℝ) (b : ℝ) (k : Momentum) : ℝ :=
  (∑ i : Fin 2, c i * (1 - Real.cos (k i.succ))) / 2 - b

/-- The complete symbol of the plane kernel. -/
def planeSymbol (F G : Momentum → ℂ) (c : Fin 2 → ℝ) (b r : ℝ) (k : Momentum) : ℂ :=
  ((1 + Real.cos (k 0)) / 2 : ℝ) * F k + background c b k + (r ^ 2 : ℝ) * G k

theorem reads_plane {F G : Momentum → ℂ} {u : SpinSpace N} (r : ℝ)
    (hF : HasSymbol (twist β ν T T 0 0) (midpoint 0 0) F)
    (hG : HasSymbol (spinKernel ν u u) 0 G) (hu : ⟪u,magnetization ν⟫_ℝ = 0) :
    Reads (planeKernel β ν T u r) (planeSymbol F G (fun i => contact β ν T T i.succ)
      (r * ⟪u,T (magnetization ν)⟫_ℝ) r) := by
  have h1 := reads_of_symbol hF
  have h2 := reads_of_symbol hG
  have hp : midpoint 0 0 = 0 := by
    funext i
    simp [midpoint]
  simp only [hp,phase_zero,one_mul] at h1 h2
  have ha := (h1.sub ((h1.difference 0).smul (1/4)))
  have hb := (Reads.sum Finset.univ fun i : Fin 2 =>
    ((reads_delta (d := 3)).difference i.succ).smul (contact β ν T T i.succ)).smul (1/4)
  have hc := (reads_delta (d := 3)).smul (r * ⟪u,T (magnetization ν)⟫_ℝ)
  refine (((ha.add hb).sub hc).add (h2.smul (r^2))).of_eq (fun x => ?_) fun k => ?_
  · simp only [planeKernel,layerKernel,contactKernel,spinKernel,inner_sub_right,hu,sub_zero]
    ring
  · simp only [planeSymbol,background,mul_one,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_div,Finset.mul_sum]
    push_cast
    simp only [Fin.sum_univ_two]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
