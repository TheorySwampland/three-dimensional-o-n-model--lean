module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridAtom

/-! Exact disintegration of linear and quadratic table integrals
into the two signed sums occurring in angle positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature.Grid

open MeasureTheory Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions)
open StatisticalMechanics.PhaseDiagram.XY (Charge)

variable {m : ℕ} {K : Fin m → Set (Point 2)} (T : Grid K)
    {w : Fin m → Point 2 → ℝ}

def coefficient (w : Fin m → Point 2 → ℝ) (j : Fin T.n) : ℝ :=
  mass K (T.atom w j)

theorem sum (hw : ∀ i, IntegrableOn (w i) (K i)) (hs : ∀ i x, x ∉ K i → w i x = 0)
    (F : (Fin m → Site) → ℝ) :
    Integrable (fun x => product w x * F (T.index x)) (domain K) ∧
    (∫ x, product w x * F (T.index x) ∂domain K) =
      ∑ j, T.coefficient w j * F (T.label j) := by
  have hh := linear (T.integrable hw) (fun j => F (T.label j))
  simp_rw [T.expand hs F] at hh
  exact hh

theorem double_sum (hw : ∀ i, IntegrableOn (w i) (K i)) (hs : ∀ i x, x ∉ K i → w i x = 0)
    (F : (Fin m → Site) → (Fin m → Site) → ℝ) :
    Integrable (fun z => (product w (first z) * product w (second z)) *
      F (T.index (first z)) (T.index (second z))) (Diagonal.domain (double K)) ∧
    (∫ z, (product w (first z) * product w (second z)) *
        F (T.index (first z)) (T.index (second z)) ∂Diagonal.domain (double K)) =
      ∑ j, T.coefficient w j * ∑ k, T.coefficient w k * F (T.label j) (T.label k) := by
  have hh := square (T.integrable hw) (fun j k => F (T.label j) (T.label k))
  simp_rw [T.expand_pair hs F] at hh
  exact hh

variable (v : Charge Site → ℝ) (p r : Charge Site) (b τ : ℝ)
    (q : (Fin m → Site) → Charge Site)

def signed (w : Fin m → Point 2 → ℝ) (x : Position m) : ℝ :=
  let l := q (T.index x)
  τ * (product w x * Angle.placement v p r b l l)

def pairedSigned (w : Fin m → Point 2 → ℝ) (z : Positions (Fin m)) : ℝ :=
  let l := q (T.index (first z))
  let k := q (T.index (second z))
  τ * ((product w (first z) * product w (second z)) *
    (Angle.placement v p r b (l/k) (l*k) + Angle.placement v p r b (l*k) (l/k)))

theorem linear_identity (hw : ∀ i, IntegrableOn (w i) (K i)) (hs : ∀ i x, x ∉ K i → w i x = 0) :
    Integrable (T.signed v p r b τ q w) (domain K) ∧
    (∫ x, T.signed v p r b τ q w x ∂domain K) =
      τ * Angle.linear v p r b (q ∘ T.label) (T.coefficient w) := by
  obtain ⟨hi,he⟩ := T.sum hw hs (fun x => Angle.placement v p r b (q x) (q x))
  refine ⟨hi.const_mul _,?_⟩
  simp only [signed,integral_const_mul,he,Angle.linear,Function.comp_apply]

theorem square_identity (hw : ∀ i, IntegrableOn (w i) (K i)) (hs : ∀ i x, x ∉ K i → w i x = 0) :
    Integrable (T.pairedSigned v p r b τ q w) (Diagonal.domain (double K)) ∧
    (∫ z, T.pairedSigned v p r b τ q w z ∂Diagonal.domain (double K)) =
      τ * Angle.square v p r b (q ∘ T.label) (T.coefficient w) := by
  obtain ⟨hi,he⟩ := T.double_sum hw hs (fun x y =>
    Angle.placement v p r b (q x / q y) (q x * q y) +
    Angle.placement v p r b (q x * q y) (q x / q y))
  refine ⟨hi.const_mul _,?_⟩
  simp only [pairedSigned,integral_const_mul,he,Angle.square,Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature.Grid
