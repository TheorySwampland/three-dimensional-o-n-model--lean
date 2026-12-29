module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Agreement
import Mathlib.Tactic.Linarith

/-! Uniformity for finite magnetic tables using the lower comparison
at the same widths as the separated observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical
open Stress.Fixed.Gap.Screen.Mode

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}
variable {A C ε δ ρ t : ℝ} {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {m k r d : ℕ} {f g : ℕ → Site → Site} {w v : ℕ → Site → ℝ}
    {U V : Point 2 → Point 2} {α β : Point 2 → ℝ}
    {τ : ℕ → ℕ} {T : Hilbert K Δ →L[ℝ] Hilbert K Δ}

open Stress.Fixed.Gap.Screen.Approximation (mass mass_pos)

variable {L : ℝ}

private theorem rows (ha : Agreement ν z n K Δ T F G φ ψ f g w v δ ρ)
    (hn : Tendsto n atTop atTop)
    (hu : ∀ᶠ j in atTop, (Report.unit ν (n j))⁻¹ ≤ L * Report.scale z (n j))
    (d : ℕ) (hC : 0 < C) (hL : 0 < L) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P Q : Monomial (n j), P.Bound ν d C → Q.Bound ν d C →
      |defect ν T (P.trimMapEval δ (f j) (w j)) (row K Δ F φ z δ P)
        (Q.trimMapEval ρ (g j) (v j)) (row K Δ G ψ z ρ Q)| ≤
        mass C L d * (mass C L d * ε) := by
  have hh : ∀ᶠ j in atTop, ∀ m ∈ Set.Iic d, ∀ k ∈ Set.Iic d,
      ∀ (l : Fin m → Fin 2) (q : Fin k → Fin 2),
      ∀ x : Fin m → ↥(Screen.shell (n j)), Spaced δ x →
      ∀ y : Fin k → ↥(Screen.shell (n j)), Spaced ρ y →
      |defect ν T (column z (f j) (w j) l x) (point K Δ F φ l (locate (n j) x))
        (column z (g j) (v j) q y) (point K Δ G ψ q (locate (n j) y))| ≤ ε := by
    refine (eventually_all_finite (Set.finite_Iic d)).mpr fun m _ =>
      (eventually_all_finite (Set.finite_Iic d)).mpr fun k _ =>
      eventually_all.mpr fun l => eventually_all.mpr fun q => ha m k l q ε he
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hu, hh]
    with j hr h₁ h₂ P Q hP hQ
  rw [trimMap_eq z, trimMap_eq z]
  exact defect_both
    (coefficient_le hr hC hL h₁ P hP (Finset.univ.filter (Spaced δ)))
    (coefficient_le hr hC hL h₁ Q hQ (Finset.univ.filter (Spaced ρ))) he.le
    (column_continuous z (f j) (w j) P.color)
    (column_continuous z (g j) (v j) Q.color)
    (fun x hx y hy => h₂ _ hP.degree _ hQ.degree P.color Q.color x
      (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2)

theorem Row.tables (h : Row ν z K Δ n) (ha : Agreement ν z n K Δ T F G φ ψ f g w v δ ρ)
    (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ P Q : Poly (n j), P.Bound ν d C → Q.Bound ν d C →
      |defect ν T (P.trimMapEval δ (f j) (w j)) (table K Δ F φ z δ P)
        (Q.trimMapEval ρ (g j) (v j)) (table K Δ G ψ z ρ Q)| ≤ ε := by
  obtain ⟨L,hL,hu⟩ := h.lower
  let A := mass C L d
  have hA := mass_pos hC hL d
  let e := ε / (((d:ℝ)*C)^2 * A^2 + 1)
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [rows ha h.grows hu d hC hL he'] with j hj P Q hP hQ
  refine le_trans (defect_both (T := T) (ν := ν)
    (w := fun i => row K Δ F φ z δ (P.term i)) (v := fun i => row K Δ G ψ z ρ (Q.term i))
    (sum_coeff hP hC) (sum_coeff hQ hC)
    (show 0 ≤ mass C L d * (mass C L d * e) by positivity)
    (fun i => (P.term i).continuous_trimMapEval δ (f j) (w j))
    (fun i => (Q.term i).continuous_trimMapEval ρ (g j) (v j))
    (fun i _ k _ => hj _ _ (hP.term i) (hQ.term k))) ?_
  have hx : (((d:ℝ)*C)^2 * A^2 + 1) * e = ε :=
    mul_div_cancel₀ _ (by positivity)
  change (d:ℝ) * C * (d * C * (A * (A * e))) ≤ ε
  linarith only [he', hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
