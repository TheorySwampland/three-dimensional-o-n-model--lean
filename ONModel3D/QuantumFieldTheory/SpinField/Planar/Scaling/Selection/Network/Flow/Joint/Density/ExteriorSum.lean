module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Output

/-! Recover the true exterior sum and propagate each output leg with the unaltered dual matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}
    {v : κ → J} {A : Hulled → κ → J}
    {t : Hulled} {m : J} {f : Fin F.ends.count → J}

variable [FiniteDimensional ℝ J]
    {d : Module.End J (κ → J)} {a b : J} {g : RemoteData F N Z I d}

local notation "D₀" => Matrix.of (Mark.Book.entry d)

theorem absorb
    (hc : Sums (fun n => Z (Frame.wrap (t,n))) b)
    (hv : ∀ n, Z t.1 = Z (Frame.wrap (t,n)) +
      ∑ j ∈ Finset.range n, ∑ i, v i * (D *ᵥ crown F Z t j) i)
    (ha : ∀ i, Sums (fun n => crown F Z t n i) (A t i)) :
    Z t.1 = (v ᵥ* D) ⬝ᵥ A t := by
  rw [← Matrix.dotProduct_mulVec]
  exact hc.constant hv (Sums.dual (a := fun n => D *ᵥ crown F Z t n)
    (Sums.mat D (p := crown F Z t) ha) v)

theorem remote_total (h : Remote F N Z I (D₀) t)
    (hc : Sums (far F N I t) a)
    (hb : Sums (wrapped F N I t) b)
    (ha : ∀ i, Sums (fun n => crown F Z t n i) (A t i))
    (g : RemoteData F N Z I d) :
    a = b + (outputRow F (outerSum F N I) ᵥ* D₀) ⬝ᵥ A t := by
  rw [← Matrix.dotProduct_mulVec,dotProduct_comm]
  exact Sums.feedback (p := fun j => D₀ *ᵥ crown F Z t j) (q := output F N I)
    hc hb (Sums.mat (D₀) (p := crown F Z t) ha) (output_sum g) h

theorem tail_total (g : RemoteData F N Z I d)
    (hb : ∀ k, Sums (fun n => total (outer F N n) (I (F.core' k (Frame.unit,n)))) (f k))
    (ha : ∀ k i, Sums (fun n => crown F Z (socket F k) n i) (A (socket F k) i)) (k) :
    outerSum F N I k = f k + (outputRow F (outerSum F N I) ᵥ* D₀) ⬝ᵥ A (socket F k) := by
  rw [← Matrix.dotProduct_mulVec,dotProduct_comm]
  exact Sums.feedback (p := fun j => D₀ *ᵥ crown F Z (socket F k) j) (q := output F N I)
    (sumOf_spec (g.2.2 k)) (hb k) (Sums.mat (D₀) (p := crown F Z (socket F k))
      (ha k)) (output_sum g) (g.2.1 k)

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
