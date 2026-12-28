module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Radial

/-! # Inverted and scaled endpoints of the radial scalar product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

open Stress.Geometry

def inverseWeight (Δ : ℝ) (F : Point 2 → Point 2) (φ : Point 2 → ℝ) (x : Point 2) :=
  radius (F x) ^ (-2 * Δ) * φ x

theorem magnetic_spin (K : Kernel 2) : spin (magneticExtension K) = K :=
  funext fun m => funext (magneticExtension_spin K m)

theorem magnetic_conformal (hc : (magneticExtension K).IsConformal (fun _ => Δ)) :
    Conformal K Δ := by
  rw [← magnetic_spin K]
  exact conformal_spin hc

theorem point_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin m → Fin 2) (q : Fin k → Fin 2)
    {x : Config 2 m} {y : Config 2 k} (hx : Good (F ∘ x)) (hy : Good (G ∘ y)) :
    ⟪point K Δ F φ l x, point K Δ G ψ q y⟫_ℝ =
      (∏ i, inverseWeight Δ F φ (x i)) * (∏ i, ψ (y i)) *
        K (m+k) (Fin.append l q) (Fin.append (inversion ∘ F ∘ x) (G ∘ y)) := by
  have hscale : ((hx.word l).scale Δ)⁻¹ = ∏ i, radius (F (x i)) ^ (-2 * Δ) := by
    change (∏ i, radius (F (x i)) ^ (2 * Δ))⁻¹ = _
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_mul, Real.rpow_neg (show 0 ≤ radius (F (x i)) from (radius_pos (hx.2.1 i)).le)]
  rw [point, point, real_inner_smul_left, real_inner_smul_right, inner_state hc l hx q hy,
    Insertion.Radial.pairing, hscale, magnetic_spin]
  simp only [inverseWeight, Finset.prod_mul_distrib, Good.word, Word.outer]
  ring!

theorem point_flow (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : BoundedOrbit (magneticExtension K) Δ) (ht : UnitRadius t)
    (q : Fin k → Fin 2) {y : Config 2 k} (hy : Good (G ∘ y)) :
    flow (magneticExtension K) Δ t (point K Δ G ψ q y) =
      point K Δ (fun x => t • G x) (fun x => t^Δ * ψ x) q y := by
  rw [point, point, map_smul, flow_state hc ho ht q hy, smul_smul,
    Finset.prod_mul_distrib, Fin.prod_const, mul_comm]
  rfl

theorem magnify (hc : Conformal K Δ) (ha : 0 < A)
    (l : Fin m → Fin 2) (q : Fin k → Fin 2)
    (a : Fin m → ℝ) (b : Fin k → ℝ)
    (x : Config 2 m) (y : Config 2 k) (hi : Function.Injective (Fin.append x y)) :
    (∏ i, A^Δ * a i) * (∏ i, A^Δ * b i) *
        K (m+k) (Fin.append l q) (Fin.append (A • x) (A • y)) =
      (∏ i, a i) * (∏ i, b i) * K (m+k) (Fin.append l q) (Fin.append x y) := by
  have he : Fin.append (A • x) (A • y) = A • Fin.append x y := by
    funext i
    cases i using Fin.addCases <;> simp
  have hh : K (m+k) (Fin.append l q) (A • Fin.append x y) =
      A^(-((m+k:ℕ):ℝ)*Δ) * K (m+k) (Fin.append l q) (Fin.append x y) := by
    simpa only [Matrix.one_mulVec, add_zero] using!
      (hc _ (Fin.append l q) _ hi).1 1 0 A (by simp) ha
  have hpow : (A ^ Δ)^m * (A ^ Δ)^k * A^(-((m+k:ℕ):ℝ)*Δ) = 1 := by
    rw [← pow_add, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_add ha,
      show Δ * ((m+k:ℕ):ℝ) + -((m+k:ℕ):ℝ)*Δ = 0 by ring, Real.rpow_zero]
  rw [he, hh, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const, Fin.prod_const]
  linear_combination (∏ i, a i) * (∏ i, b i) *
    K (m+k) (Fin.append l q) (Fin.append x y) * hpow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
