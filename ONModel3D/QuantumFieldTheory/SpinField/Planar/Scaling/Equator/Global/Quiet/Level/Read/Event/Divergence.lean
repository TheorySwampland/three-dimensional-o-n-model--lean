module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Binary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Trial
import all UniqueCFT.Entropy.WordEntropy

/-! Relative entropy for finite factors without normalizing the two
vectors. The linear subtraction in the integral uses the actual mass
of the first vector. This also covers measurement outcomes of mass zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open MeasureTheory Set Corner.Linear
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score)
open UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y : H} {m : ℕ} {S : Spectrum M (Fin m)}

def difference (M : VonNeumannAlgebra H) (x y : H) (t : ℝ) : ℝ :=
  score M (expect x) (expect y) t - ‖x‖^2 * (1/(1+t))

def divergence (M : VonNeumannAlgebra H) (x y : H) : ℝ :=
  ∫ t in Ioi (0:ℝ), difference M x y t

theorem spectral (h : Factor M) (hs : Supported M x y) (hS : S.Diagonal y) :
    IntegrableOn (difference M x y) (Ioi 0) ∧
    divergence M x y = -factorEntropy x M - ∑ j, S.weights x j * Real.log (S.weights y j) := by
  obtain ⟨n,R,hR⟩ := h.exists_diagonal x
  have hw (j : Fin m) (hj : 0 < S.weights x j) : 0 < S.weights y j := by
    refine lt_of_le_of_ne ((S.ray j).weight_nonneg y) fun hz => hj.ne' ?_
    exact ((S.ray j).weight_zero_iff x).mpr
      (hs _ (S.ray j).mem (((S.ray j).weight_zero_iff y).mp hz.symm))
  let f (i : Fin n) (j : Fin m) := atom (R.weights x i) (S.weights y j) (R.overlap S x i j)
  have hp (i : Fin n) (j : Fin m) (hn : R.overlap S x i j ≠ 0) :
      0 < R.weights x i ∧ 0 < S.weights y j :=
    ⟨(hR.positive S hn).1,hw j (hR.positive S hn).2⟩
  have hi (i : Fin n) (j : Fin m) : IntegrableOn (f i j) (Ioi 0) := (atom_integral (hp i j)).1
  have he : EqOn (difference M x y) (fun t => ∑ i, ∑ j, f i j t) (Ioi 0) := by
    intro t ht
    have hh (i : Fin n) (j : Fin m) : f i j t =
        R.overlap S x i j * R.weights x i / (S.weights y j + t * R.weights x i) -
        R.overlap S x i j * (1 / (1+t)) := atom_eq (fun hn => (hp i j hn).1) t
    simp only [difference,spectral_score hR hS ht,hh,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hR.row S,Mix.weights_sum]
  have hi' (i : Fin n) : IntegrableOn (fun t => ∑ j, f i j t) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
    (integrable_finsetSum _ fun i _ => hi' i),?_⟩
  have hv : divergence M x y =
      ∑ i, ∑ j, R.overlap S x i j * (Real.log (R.weights x i) - Real.log (S.weights y j)) := by
    rw [divergence,setIntegral_congr_fun measurableSet_Ioi he,
      integral_finsetSum _ (fun i _ => hi' i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => (atom_integral (hp i j)).2
  rw [hv,hR.factor_eq,entropy,neg_neg]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => R.overlap S x i j * Real.log (S.weights y j))]
  simp only [← Finset.sum_mul,hR.row S,hR.column S]

theorem integrable (h : Factor M) (hs : Supported M x y) :
    IntegrableOn (difference M x y) (Ioi 0) := by
  obtain ⟨_,_,hS⟩ := h.exists_diagonal y
  exact (spectral h hs hS).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
