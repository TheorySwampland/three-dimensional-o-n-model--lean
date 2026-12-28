module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.BandWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Layer

/-! Factor a signed one-leg difference before applying any prediction estimate.
The same weights apply to a moving shell and to the final ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {n : ℕ} {b : Spacing} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
    {X : Finset Site} {Y : Fin n → Finset Site}

/-- Radial cutoff and the original magnetic test of each leg. -/
def legWeight (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) (k : Fin n) (y : Site) : ℝ :=
  legCut j bottom i k (position b x - position b y) * f k (position b y) (l k)

/-- Extract the volume and the tensor test at the moving center. -/
theorem term_leg (b : Spacing) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (j : ℕ) (bottom : Bool) (i : Fin n) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3)
    (x : Site) (y : Fin n → Site) :
    term b f A (legMask j bottom i) l t x y =
      b.val ^ 3 * (A (position b x) t.1 t.2 / 2) *
        packetCoeff b (legWeight b f l j bottom i x) y := by
  simp only [term, testWeight, legMask, packetCoeff, legWeight, Finset.prod_mul_distrib,
    Function.comp_apply, Fin.cons_zero, Fin.cons_succ, Nat.mul_add, Nat.mul_one, pow_add]
  ring

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration)

theorem gridSum_leg (k : ℕ) (W : Part → Width)
    (hx : ∀ x ∉ X, A (position b x) = 0) (hy : ∀ i y, y ∉ Y i → f i (position b y) = 0)
    (j : ℕ) (bottom : Bool) (i : Fin n) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    gridSum b (testWeight f A (legMask j bottom i) l t)
      (word ν Δ B z D b k (slots W l t)) =
      ∑ x ∈ X, b.val ^ 3 * (A (position b x) t.1 t.2 / 2) *
        packetMoment ν (readTensor Δ B z D b k (Insertion.pair t) W) z b l x Y
          (legWeight b f l j bottom i x) := by
  rw [gridSum_term hx hy]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (g : Fin n → Site → ℝ) :
      packetMoment ν (readTensor Δ B z D b k (Insertion.pair t) W) z b l x Y g =
        response ν Δ B z D b k W l t x (Fintype.piFinset Y) (packetCoeff b g) := by
    rw [packetMoment, packet_polynomial]
    rfl
  rw [he, response_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [term_leg, mul_assoc]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
