module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Barrier
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Hessian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! At contact both barriers give directional curvature bounds weighted by
the actual second derivative of the cost in each coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Set Transport MeasureTheory

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
  {φ ψ : (ι → ℝ) → ℝ} {c : ℝ → ℝ} {H s : ℝ}
  {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

private theorem curvature_term (hc : Smooth c) (hs : 0 < s) (z a : ℝ) :
    HasCurvature (fun t => s * c ((s * z + t * a) / s))
      (s⁻¹ * (deriv (deriv c) z * a ^ 2)) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => (s * z + t * a) / s) (a / s) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const a).const_add (s * z)).div_const s
  refine ⟨fun t => s * (deriv c ((s * z + t * a) / s) * (a / s)), fun t => ?_, ?_⟩
  · exact ((hc.hasDerivAt _).comp t (h1 t)).const_mul s
  · have h2 := (hc.hasDerivAt_deriv z).comp_of_eq 0 (h1 0) (by field_simp; ring)
    exact ((h2.mul_const (a / s)).const_mul s).congr_deriv (by field_simp)

theorem curvature_action (hc : Smooth c) (hs : 0 < s) (x y a : E) :
    HasCurvature (fun t : ℝ => action c s (s • (x - y) + t • a))
      (s⁻¹ * ∑ i, weight c (x, y) i * (a i) ^ 2) := by
  simp only [action, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, weight]
  exact HasCurvature.sum fun i => curvature_term hc hs (x i - y i) (a i)

theorem curvature_lower (hc : Smooth c) (hs : 0 < s) (φ : E → ℝ) (x y a : E) :
    HasCurvature (fun t : ℝ => lower c φ s x (point s (x, y) + t • a))
      (-s⁻¹ * ∑ i, weight c (x, y) i * (a i) ^ 2) := by
  have h1 (t : ℝ) : x - (point s (x, y) + t • a) = s • (x - y) + t • (-a) := by
    rw [← fst_sub_point, smul_neg]
    abel
  simp only [lower, h1, neg_mul]
  simpa only [Pi.neg_apply, neg_sq] using (curvature_action hc hs x y (-a)).const_sub (φ x)

theorem curvature_upper (hc : Smooth c) (hs : s < 1) (ψ : E → ℝ) (x y a : E) :
    HasCurvature (fun t : ℝ => upper c ψ s y (point s (x, y) + t • a))
      ((1 - s)⁻¹ * ∑ i, weight c (x, y) i * (a i) ^ 2) := by
  have h1 (t : ℝ) : point s (x, y) + t • a - y = (1 - s) • (x - y) + t • a := by
    rw [← point_sub_snd]
    abel
  simp only [upper, h1]
  exact (curvature_action hc (sub_pos.mpr hs) x y a).sub_const (ψ y)

/-- Sandwich the line restriction between the two touching barriers. -/
theorem contact_hessian (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (hs : s ∈ Ioo 0 1)
    (hd : Dual K (cost c) π φ ψ) (he : Envelope K (upper c ψ s) s⁻¹ f g)
    (hf : ∀ w, HasFDerivAt f (dotProductCLM (g w)) w)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (heq : φ x + ψ y = cost c (x, y))
    {D : E →L[ℝ] E} (hD : HasFDerivAt g D (point s (x, y))) (a : E) :
    -s⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2) ≤ dotProduct (D a) a ∧
      dotProduct (D a) a ≤ (1 - s)⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2) := by
  obtain ⟨h1, h2, -⟩ := envelope_contact hc hb hs hd he hx hy heq
  have hF := curvature_line hf hD a
  refine ⟨(curvature_lower hc hs.1 φ x y a).mono hF (by simpa using h1) (fun t => ?_),
    hF.mono (curvature_upper hc hs.2 ψ x y a) (by simpa using h2) (fun _ => he.le _ hy)⟩
  exact he.maximal _ _ (lower_minorant hc hb hs hd hx _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
