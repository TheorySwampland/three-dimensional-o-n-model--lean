module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar

/-!
# Ward criteria for a single planar field

At each even order at least four, fix an ordered component word. Its
time-direction equation can be checked on one open patch of separated
Euclidean products or on the real boundary of its own Wick kernel.
Orthogonal spin symmetry handles odd orders. Similarity of the separated
densities follows from reconstruction and the dilation law of this field.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ}
    (hr : Reconstructs μ M W) (hk : RepresentsSeparated M K)
    (ha : Analytic K) (hs : Scales μ Δ) (ho : OrthogonalLaw μ)

include hr hk ha hs ho

/-- A single infinitesimal time-direction identity per higher even word suffices. -/
theorem of_germ (h : ∀ n, 4 ≤ n → Even n → ∀ l, Germ Δ (K n l)) : Conformal K Δ :=
  higher ha (similar hr hk hs) ho hr.1 hk h

/-- A local sum of varied real component moments suffices. -/
theorem of_tested
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Tested μ Δ l) :
    Conformal K Δ :=
  of_germ hr hk ha hs ho fun n hn he l => (h n hn he l).germ hr.1 hk

/-- In particular, one may always use the positive, strictly increasing
time chamber, with the chosen labels in their given order. -/
theorem of_ordered
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      TestedOn μ Δ l (orderedPositiveTimeRegion 2 n)) :
    Conformal K Δ :=
  of_tested hr hk ha hs ho fun n hn he l => (h n hn he l).ordered

/-- Real-time vacuum identities enter through the joint Wick pair.
No assumption about rotation of the labels or symmetry of an individual
mixed Wightman distribution is made. -/
theorem of_realTime (h : ∀ n, 4 ≤ n → Even n → ∀ l, RealTime Δ (W n l)) :
    Conformal K Δ :=
  of_germ hr hk ha hs ho fun n hn he l => (h n hn he l).germ hr.2.2.1 hk

/-- A spacetime neighborhood of the origin suffices for each real-time word.
Compact supports can overlap, and the neighborhood can vary with the word. -/
theorem of_localRealTime (h : ∀ n, 4 ≤ n → Even n → ∀ l, LocalRealTime Δ (W n l)) :
    Conformal K Δ :=
  of_realTime hr hk ha hs ho fun n hn he l => (h n hn he l).global hr.2.2.1 hk (similar hr hk hs)

/-- Even the translation term of the unit diamond generator can be left
in the local identity. Two dilations of each word eliminate it. -/
theorem of_unitDiamond (h : ∀ n, 4 ≤ n → Even n → ∀ l, UnitDiamond Δ (W n l)) :
    Conformal K Δ :=
  of_localRealTime hr hk ha hs ho fun n hn he l =>
    (h n hn he l).localRealTime hr.2.2.1 hk (similar hr hk hs)

/-- Finite hyperbolic time covariance on one small neighborhood for each
word gives conformal covariance of the complete separated family. -/
theorem of_flow (h : ∀ n, 4 ≤ n → Even n → ∀ l, PreservesFlow Δ (W n l)) :
    Conformal K Δ :=
  of_unitDiamond hr hk ha hs ho fun n hn he l => (h n hn he l).unitDiamond

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
