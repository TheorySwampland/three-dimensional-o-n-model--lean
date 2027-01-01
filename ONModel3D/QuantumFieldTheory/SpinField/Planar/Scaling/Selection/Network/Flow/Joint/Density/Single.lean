module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Value

/-! Use one marked root with the ordinary measured samples at all subsequent projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}

def Local (F : Frame κ) (N : Tuning κ) (Z₀ Z : Family → J)
    (I : Family → Point 2 → J) (q e m : J) (D : Matrix κ κ J)
    (W : Fin 2 → κ → J) (t : Rooted) (z : J) : Prop :=
  (∀ n, e * z = q^n * Z (F.husk N (t,n)) +
    ∑ j ∈ Finset.range n, ∑ i, stem F N Z q t j i * (D *ᵥ W t.2.2) i) ∧
  (∀ n, e * (total (close F N t n) (I (plain t)) - m * z) =
    masked F N Z I q m t n +
      ∑ j ∈ Finset.range n, ∑ i, stem F N Z q t j i *
        (D *ᵥ input F N Z₀ I e m t.2.2 (n-(j+1))) i) ∧
  ∀ μ : Module.Dual ℝ J, Summable fun n => μ (total (close F N t n) (I (plain t)) - m * z)

variable [FiniteDimensional ℝ J] {A : Rooted → κ → J} {H U R : Rooted → J}
    {W : Fin 2 → κ → J} {t : Rooted} {z : J}
    (g : ∀ k, Sample F N Z₀ Z I q e m D A H U R W (F.sample N k t.2.2))

include g in
theorem Local.eq (h : Local F N Z₀ Z I q e m D W t z)
    (ha : ∀ i, Sums (fun n => stem F N Z q t n i) (A t i))
    (hu : Sums (fun n => q^n * Z (F.husk N (t,n))) (U t))
    (hm : Sums (masked F N Z I q m t) (H t - U t * m))
    (δ : J) :
    H t - U t * m + A t ⬝ᵥ (D *ᵥ (inputRow F N t.2.2 R - δ • W t.2.2)) =
      e * (sumOf (fun n => total (close F N t n) (I (plain t)) - m * z) - δ * z) := by
  have hv := ((sumOf_spec h.2.2).left e).feedback
    (p := stem F N Z q t) (q := fun n => D *ᵥ input F N Z₀ I e m t.2.2 n)
    hm ha (Sums.mat D (p := input F N Z₀ I e m t.2.2) (sample_input g)) h.2.1
  have hw := hu.constant h.1 (Sums.dot (a := stem F N Z q t) ha (D *ᵥ W t.2.2))
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← add_sub_assoc,← hv,← hw,mul_sub,mul_left_comm δ]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
