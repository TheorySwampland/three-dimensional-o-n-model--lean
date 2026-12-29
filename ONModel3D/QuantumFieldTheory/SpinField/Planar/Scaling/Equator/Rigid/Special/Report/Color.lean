module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color

/-! Reflect one internal coordinate of the field and the same coordinate
of every Gaussian report. The scalar root reading is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Radial
open Selection.Meet.Restart.Tagged
open Recovery.Letter.Restart.Symmetry (Signed spin_component point)
open Stress.Shear.Net.Law
open Fixed.Construction Fixed.Construction.Posterior
open Fixed.Construction.Mesh

variable {Q : FieldLaw 2} {Δ : ℝ} {I : Type}

private theorem spatial_id (f : SpinTest 2) : Omit.spatial 1 f = f := by
  apply SchwartzMap.ext
  intro x
  change f ((point 1).symm x) = f x
  rw [map_one]
  rfl

private theorem flipped (d j : Fin 2) (f : RealTest) :
    Omit.internal (Interior.color d).2 (componentTest (N := 2) j f) =
      (Interior.color d).2.sign j • componentTest (N := 2) j f :=
  SchwartzMap.ext fun x => spin_component (Interior.color d).2 j f x

private theorem flip_twice (d : Fin 2) (ω : Field 2) :
    Omit.transform (Interior.color d) (Omit.transform (Interior.color d) ω) = ω := by
  apply ContinuousLinearMap.ext
  intro f
  change ω (Omit.spatial 1 (Omit.internal (Interior.color d).2
    (Omit.spatial 1 (Omit.internal (Interior.color d).2 f)))) = ω f
  rw [spatial_id,spatial_id]
  apply congrArg ω
  conv_lhs => rw [← sum_component_project f]
  rw [map_sum,map_sum]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (sum_component_project f)
  change Fin 2 at j
  rw [flipped, map_smul, flipped, smul_smul, ← sq, Signed.sign_sq, one_smul]

variable (s : System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (d : Fin 2)

private def reflectField : Field 2 ≃ᵐ Field 2 where
  toFun := Omit.transform (Interior.color d)
  invFun := Omit.transform (Interior.color d)
  left_inv := flip_twice d
  right_inv := flip_twice d
  measurable_toFun := ((Omit.internal (Interior.color d).2).precomp ℝ).continuous.measurable.comp
    (Omit.measurable_rotate _)
  measurable_invFun := ((Omit.internal (Interior.color d).2).precomp ℝ).continuous.measurable.comp
    (Omit.measurable_rotate _)

private theorem eval (ω : Field 2) (j : Fin 2) (f : RealTest) :
    reflectField d ω (componentTest j f) = (Interior.color d).2.sign j * ω (componentTest j f) := by
  change ω (Omit.spatial 1 (Omit.internal (Interior.color d).2 (componentTest j f))) = _
  rw [spatial_id,flipped,map_smul,smul_eq_mul]

variable (root : I) (pos : I → Point 2) (f : I → RealTest) (v : I → Axis → RealTest)
    [Fintype I] {y z : I × Fin 2 → ℝ}
local notation "T" => Table.scalar root pos f v

private theorem density (hy : ∀ u : I × Fin 2, z u = (Interior.color d).2.sign u.2 * y u) (ω : Field 2) :
    likelihood (T).S z (reflectField d ω) = likelihood (T).S y ω := by
  unfold likelihood
  congr 3
  refine Finset.sum_congr rfl fun u _ => ?_
  change (z u - reflectField d ω (componentTest u.2 (f u.1))) ^ 2 =
    (y u - ω (componentTest u.2 (f u.1))) ^ 2
  rw [hy,eval,← mul_sub,mul_pow,Signed.sign_sq,one_mul]

omit [Fintype I] in
private theorem velocity (hy : ∀ u : I × Fin 2, z u = (Interior.color d).2.sign u.2 * y u)
    (i : I) (b : Axis) (ω : Field 2) :
    score (T).S (T).V z i b (reflectField d ω) = score (T).S (T).V y i b ω := by
  unfold score
  refine Finset.sum_congr rfl fun j _ => ?_
  change (z (i,j) - reflectField d ω (componentTest j (f i))) *
    reflectField d ω (componentTest j (v i b)) =
    (y (i,j) - ω (componentTest j (f i))) * ω (componentTest j (v i b))
  rw [hy,eval,eval,← mul_sub,mul_mul_mul_comm,← sq,Signed.sign_sq,one_mul]

include s ho in
private theorem average (hy : ∀ u : I × Fin 2, z u = (Interior.color d).2.sign u.2 * y u) {X Y : Field 2 → ℝ}
    (he : ∀ ω, Y (reflectField d ω) = X ω) :
    Posterior.posterior (normalizedLaw Q) (T).S z Y = Posterior.posterior (normalizedLaw Q) (T).S y X := by
  unfold Posterior.posterior
  have hp : MeasurePreserving (reflectField d) (normalizedLaw Q).toMeasure
      (normalizedLaw Q).toMeasure := transform_ae s.normalized ho (Interior.color d)
  rw [← hp.integral_comp' (fun ω => Y ω * likelihood (T).S z ω),
    ← hp.integral_comp' (likelihood (T).S z)]
  simp only [density d root pos f v hy, he]

include s ho in
private theorem cumulant (hy : ∀ u : I × Fin 2, z u = (Interior.color d).2.sign u.2 * y u) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      mixed (normalizedLaw Q) (T).S (T).V z n i b = mixed (normalizedLaw Q) (T).S (T).V y n i b := by
  let q := score (T).S (T).V
  let E := fun w => Posterior.posterior (normalizedLaw Q) (T).S w
  have ht := velocity d root pos f v hy
  have h₁ (i : I) (a : Axis) : E z (q z i a) = E y (q y i a) :=
    average s ho d root pos f v hy (ht i a)
  have h₂ (i j : I) (a b : Axis) :
      E z (q z i a * q z j b) = E y (q y i a * q y j b) :=
    average s ho d root pos f v hy (by simp only [q, Pi.mul_apply, ht, implies_true])
  have h₃ (i j k : I) (a b c : Axis) :
      E z (q z i a * q z j b * q z k c) = E y (q y i a * q y j b * q y k c) :=
    average s ho d root pos f v hy (by simp only [q, Pi.mul_apply, ht, implies_true])
  dsimp only [E,q] at h₁ h₂ h₃
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · rfl
  · rfl
  · simp only [mixed, h₁, h₂]
  · simp only [mixed, h₁, h₂, h₃]
  · rfl

private def rotation (d : Fin 2) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  Color.action (Interior.color d).2.perm (fun i => !(Interior.color d).2.flip i)

private theorem turn_apply (ξ : I × Fin 2 → ℝ) (u : I × Fin 2) :
    turn I (rotation d).symm ξ u = (Interior.color d).2.sign u.2 * ξ u := by
  change (rotation d).symm (colors ξ u.1) u.2 = _
  refine (Color.action_symm_apply (Interior.color d).2.perm
    (fun i => !(Interior.color d).2.flip i) (colors ξ u.1) u.2).trans ?_
  have hs : Color.coeff (fun i => !(Interior.color d).2.flip i) u.2 = (Interior.color d).2.sign u.2 := by
    cases h : (Interior.color d).2.flip u.2 <;> simp [Color.coeff,Signed.sign,h,Stress.direction]
  exact congrArg (· * ξ u) hs

include s ho in
private theorem observe (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (ω : Field 2) :
    (T).read (normalizedLaw Q) n i b (reflectField d ω) = (T).read (normalizedLaw Q) n i b ω := by
  unfold Table.read meanMixed
  rw [← (noise_turn I (rotation d).symm).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine cumulant s ho d root pos f v ?_ n i b
  intro u
  change reflectField d ω (componentTest u.2 (f u.1)) + turn I (rotation d).symm ξ u =
    (Interior.color d).2.sign u.2 * (ω (componentTest u.2 (f u.1)) + ξ u)
  rw [eval,turn_apply,mul_add]

include s ho in
theorem color_root (M : ℝ) (w : Response.Root.Weight I) (ω : Field 2) :
    let U := Table.scalar root pos f v
    U.rootRead (normalizedLaw Q) M w (Omit.transform (Interior.color d) ω) =
      U.rootRead (normalizedLaw Q) M w ω := by
  change (T).rootRead (normalizedLaw Q) M w (reflectField d ω) = _
  simp only [Table.rootRead,Table.layer,observe s ho d root pos f v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
