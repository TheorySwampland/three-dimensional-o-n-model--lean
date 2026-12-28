module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Axis

/-! Only the neutral two-leg response enters the positivity test.
Translation of the inverted pair to its midpoint is the only special
conformal motion used. No normalization or homogeneity is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open Fixed (polarization)

variable {K : Kernel 2} {Δ : ℝ}

/-- A radial matrix element in inverted coordinates. The two magnetic
legs are summed over their common color. -/
abbrev PairResponse := Point 2 → Point 2 → Tensor →ₗ[ℝ] ℝ

def half (p q : Point 2) : Point 2 := (1 / 2 : ℝ) • (p - q)

def diameters (P : PairResponse) (r : ℝ) : Response :=
  fun u => P (r • u.val) (-(r • u.val))

structure Admitted (K : Kernel 2) (Δ : ℝ) (P : PairResponse) : Prop where
  center : ∀ p q : Point 2, p ≠ 0 → q ≠ 0 → p ≠ q → P p q = P (half p q) (-(half p q))
  rotation : ∀ r : ℝ, 0 < r → Covariant (diameters P r)
  radial : ∀ r : ℝ, 0 < r →
    (fun u => diameters P r u (polarization .diagonal)) ∈ closure {f | Reads K Δ f}

theorem half_ne {p q : Point 2} (hne : p ≠ q) : half p q ≠ 0 :=
  smul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) (sub_ne_zero.mpr hne)

theorem Admitted.vanishes {P : PairResponse} (hP : Admitted K Δ P)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    {p q : Point 2} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (A : Tensor) (ht : A.trace = 0) : P p q A = 0 := by
  let r := radius (half p q)
  have hr : 0 < r := radius_pos (half_ne hne)
  let u : Direction := ⟨r⁻¹ • half p q, by
    rw [radius_smul (inv_pos.mpr hr).le]
    exact inv_mul_cancel₀ hr.ne'⟩
  have hu : r • u.val = half p q := smul_inv_smul₀ hr.ne' _
  have hz := response_zero_of_shear hc hb (hP.rotation r hr) (hP.radial r hr) u A ht
  rw [diameters, hu] at hz
  rw [hP.center p q hp hq hne]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
