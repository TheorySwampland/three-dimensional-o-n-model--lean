module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Composing the ratio identity at two spherical radii gives a
dilation identity. It is the measured covariance, not a power kernel,
that normalizes each entry at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open Reheat.Reconstruction (inverted)
open Length (Band)
open Infrared (zoom)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {η c C r : ℝ} {m : ℕ}
    {a z : ℕ → Spacing} {b : ℕ → Band} {X : Config 2 (m+m)}

theorem value_scale (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r) (hp : 0 < profile P r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp) Q)
    (hi : Function.Injective X) :
    Reconstruction.value P (r • X) = profile P r ^ m * Reconstruction.value Q X := by
  rw [Reconstruction.value,Reconstruction.value,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Sparse.scale h hS hr hp h' l hi,mul_left_comm]

theorem pair_scale (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r) (hp : 0 < profile P r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp) Q)
    {x y : Point 2} (hxy : x ≠ y) :
    pair P (r • x) (r • y) = profile P r * pair Q x y := by
  have hi : Function.Injective (![x,y] : Config 2 (1+1)) := Matrix.injective_pair_iff_ne.mpr hxy
  have he : r • (![x,y] : Config 2 (1+1)) = ![r • x,r • y] := by funext i; fin_cases i <;> rfl
  have hu := Sparse.scale (x := ![x,y]) (n := 1) h hS hr hp h' ![0,0] hi
  erw [he,pow_one] at hu
  unfold pair
  erw [hu,mul_left_comm]
  rfl

theorem product_scale (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r) (hp : 0 < profile P r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp) Q)
    (hi : Function.Injective X) :
    product P (r • X) = profile P r ^ m * product Q X := by
  have he (i : Fin m) := pair_scale h hS hr hp h' (different hi i)
  simp only [product,Pi.smul_apply,he,Finset.prod_mul_distrib,Fin.prod_const]

theorem ratio_scale (h : Realization S b a z P) (hS : IsRawField S)
    (hr : 0 < r) (hp : 0 < profile P r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp) Q)
    (hi : Function.Injective X) : ratio P (r • X) = ratio Q X := by
  rw [ratio,ratio,value_scale h hS hr hp h' hi,product_scale h hS hr hp h' hi]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')

theorem scaled_positions (hr : 0 < r) (ha : Away X) :
    r • positions (r • X) = positions X := by
  funext i
  change r • ((Interaction.radius (r • X i) ^ 2)⁻¹ • (r • X i)) =
    (Interaction.radius (X i) ^ 2)⁻¹ • X i
  have he : Interaction.radius (r • X i) = r * Interaction.radius (X i) :=
    Stress.Geometry.radius_smul hr.le _
  rw [he,smul_smul,smul_smul]
  congr 1
  have hp := Collision.radius_pos (ha i)
  field_simp

def Stable (P : FieldLaw 2) (m : ℕ) (r : ℝ) : Prop :=
  ∀ X : Config 2 (m+m), Function.Injective X → Away X → ratio P (r • X) = ratio P X

theorem Inverts.stable (ha : Inverts P m) (hb : Inverts (zoom P (profile P) r) m)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hr : 0 < r) : Stable P m (r*r) := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive r hr
  obtain ⟨_,_,_,h⟩ := hP
  have h' := h.dilate hS hg hη hc hr hp
  intro X hi hx
  have hj : Function.Injective (r • X) := fun _ _ he => hi (smul_right_injective _ hr.ne' he)
  have hz : Away (r • X) := fun i => smul_ne_zero hr.ne' (hx i)
  rw [mul_smul,ratio_scale h hS hr hp h' hj,← hb _ hj hz,
    ← ratio_scale h hS hr hp h' (inverted hj),scaled_positions hr hx,ha _ hi hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
