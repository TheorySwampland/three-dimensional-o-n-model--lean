module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Invariant

/-! Each term of the uncontracted initial operation lies in the
alternating tensor square of the neutral space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label Cut charge)
open Thermal.Dose.Leg.Insert (neutral)
open Double (wedge skew)

theorem head_good {z : Config 2 n} (hz : Good (Fin.append z a.z)) : Good z := by
  refine ⟨(Fin.append_injective_iff.mp hz.1).1,fun i => ?_,fun i => ?_⟩
  · simpa only [Fin.append_left] using hz.2.1 (Fin.castAdd a.n i)
  simpa only [Fin.append_left] using hz.2.2 (Fin.castAdd a.n i)

private theorem read_mem {z : Config 2 n} (hz : Good z) {q : Fin n → Bool}
    (hq : charge q = 0) : cosine K Δ z q ∈ neutral K Δ :=
  cosine_mem K Δ ⟨n,q,z,hz⟩ hq

private theorem append_zero {q : Fin n → Bool} {q' : Fin m → Bool} (hq : charge q = 0)
    (hq' : charge q' = 0) : charge (Fin.append q q') = 0 := by
  rw [charge,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  exact (congrArg₂ (·+·) hq hq').trans (zero_add _)

theorem join_mem {z : Config 2 n} {q : Fin n → Bool} (hz : Good (Fin.append z a.z))
    (hq : charge q = 0) (ha : charge a.q = 0) :
    join K Δ q a.q z a.z ∈ neutral K Δ := by
  have hd : charge (fun i => !(q i)) = 0 := by
    have h (b : Bool) : Thermal.Dose.Neutral.Fourier.sign (!b) =
        -Thermal.Dose.Neutral.Fourier.sign b := by
      cases b <;> simp [Thermal.Dose.Neutral.Fourier.sign]
    simp only [charge,h,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg hq).trans neg_zero
  exact (neutral K Δ).smul_mem _ ((neutral K Δ).add_mem
    (read_mem hz (append_zero hq ha)) (read_mem hz (append_zero hd ha)))

theorem linear_mem (ha : charge a.q = 0) {p : Location} (hp : p ∈ R.site) :
    linear K Δ a p ∈ skew (neutral K Δ) := by
  have he : charge ![true,false] = 0 := by decide
  exact Double.skew_mem (read_mem (head_good (R.pair hp)) he)
    (join_mem (R.pair hp) he ha)

theorem piece_mem (ha : charge a.q = 0) {u : Location × Location} (hu : u ∈ R.clear)
    (b : Bool) : piece K Δ a u b ∈ skew (neutral K Δ) :=
  Double.skew_mem (read_mem (head_good (R.quad hu)) (twin_neutral b))
    (join_mem (R.quad hu) (twin_neutral (!b)) ha)

theorem quadratic_mem (ha : charge a.q = 0) {u : Location × Location} (hu : u ∈ R.clear) :
    quadratic K Δ a u ∈ skew (neutral K Δ) :=
  (skew (neutral K Δ)).smul_mem _ ((skew (neutral K Δ)).add_mem
    (piece_mem ha hu true) (piece_mem ha hu false))

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
