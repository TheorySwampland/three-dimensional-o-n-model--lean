module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! Simultaneous dilations preserve the limiting raw charge ratio.
Inversion takes the dilation to its reciprocal, so a one-sided mesh
test can be moved to a patch meeting the unit sphere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Heat.Sign (coefficient)
open Length (Band)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {m : ℕ} {Δ r : ℝ} {X : Config 2 (m+m)} {V : Set (Point 2)}

private theorem scaled (hr : 0 < r) (x : Point 2) :
    Interaction.radius (r • x) = r * Interaction.radius x :=
  OrderedPhase.Flat.radius_smul hr.le x

private theorem pair_scale (hr : 0 < r) (Δ : ℝ) (X : Config 2 (m+m)) :
    pairProduct Δ (r • X) = r ^ (-((m+m:ℕ):ℝ) * Δ) * pairProduct Δ X := by
  have hp (x y : Point 2) : powerKernel Δ (r • x) (r • y) =
      r ^ (-2 * Δ) * powerKernel Δ x y := by
    have hx : 0 ≤ Interaction.radius (x-y) := Real.sqrt_nonneg _
    rw [powerKernel,powerKernel,← smul_sub,scaled hr,
      Real.mul_rpow hr.le hx]
  simp only [pairProduct,Pi.smul_apply,hp, Finset.prod_mul_distrib, Fin.prod_const,
    ← Real.rpow_mul_natCast hr.le]
  rw [show -2 * Δ * (m:ℝ) = -((m+m:ℕ):ℝ) * Δ by push_cast; ring]

theorem ratio_scale (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (hr : 0 < r) (hi : Function.Injective X) :
    value P (r • X) / pairProduct Δ (r • X) = value P X / pairProduct Δ X := by
  obtain ⟨_,_,hw⟩ := h.reconstructs hS
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hw
  have hc := FirstZero.Ball.similar hw (Equator.Magnetic.represents hw.1 hk) hs
  let w := r ^ (-((m+m:ℕ):ℝ) * Δ)
  have hu (l : Fin (m+m) → Fin 2) :
      Equator.Magnetic.kernel P (m+m) l (r • X) =
        w * Equator.Magnetic.kernel P (m+m) l X := by
    simpa only [Matrix.one_mulVec,add_zero] using!
      hc (m+m) l X hi 1 0 r (by simp) hr
  have hv : value P (r • X) = w * value P X := by
    rw [value,value,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hu, mul_left_comm]
  rw [hv, pair_scale hr]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne'

private theorem positions_scale (hr : 0 < r) (ha : FirstZero.Ball.Away X) :
    positions (r • X) = r⁻¹ • positions X := by
  funext i
  change (Interaction.radius (r • X i) ^ 2)⁻¹ • (r • X i) =
    r⁻¹ • ((Interaction.radius (X i) ^ 2)⁻¹ • X i)
  rw [scaled hr,smul_smul,smul_smul]
  congr 1
  have hp := radius_pos (ha i)
  field_simp

theorem RatioTest.dilate (he : RatioTest S P V) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hr : 0 < r) (hz : 0 ∉ V) :
    RatioTest S P {x | r • x ∈ V} := by
  intro m hm X hi hx ε hε
  have hj : Function.Injective (r • X) := by
    intro i j hij
    exact hi (smul_right_injective (Point 2) hr.ne' hij)
  have ha : FirstZero.Ball.Away X := by
    intro i e
    have hv : r • X i ∈ V := hx i
    rw [e,smul_zero] at hv
    exact hz hv
  have hp := he.bound hS hs hm hj hx
  rw [positions_scale hr ha,ratio_scale h hS hs hr hi,
    ratio_scale h hS hs (inv_pos.mpr hr) (inverted hi)] at hp
  have ht := (quotient_limit h hS hs hi).eventually_lt
    ((quotient_limit h hS hs (inverted hi)).add_const ε)
    (hp.trans_lt (lt_add_of_pos_right _ hε))
  exact ⟨b,a,z,h,(ht.mono fun _ h' => h'.le).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
