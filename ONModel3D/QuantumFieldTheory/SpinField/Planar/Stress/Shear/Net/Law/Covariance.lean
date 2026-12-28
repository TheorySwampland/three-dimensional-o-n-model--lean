module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Affine

/-! A rigidly averaged design gives the tensor and parity laws on
the ordinary magnetic space, before radial reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Scaling.Transformation.Similarity
open Critical.Interaction (Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)
open Matrix
open Fixed (cubeMatrix)
open scoped ContDiff

variable {I A : Type} [MeasurableSpace A] {D : A → Table I}
    {μ : FieldLaw 2} {x : Point 2} {r c B M L : ℝ}
    {N : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {P : Measure A}

def Covariant (P : Measure A) (D : A → Table I) (x : Point 2) : Prop :=
  ∀ i s, ∃ τ : A ≃ᵐ A, MeasurePreserving τ P P ∧ ∀ᵐ a ∂P,
    Table.Turned (motion x (frame i s) (frame_orthogonal i s))
      (perm i) (flips i s) (D a) (D (τ a))

theorem motion_neutral (x : Point 2) (i : Fin 4) (s : Bool)
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (f g : RealTest) :
    ∀ᵐ φ ∂μ.toMeasure, neutral hm.products f g (motion x (frame i s) (frame_orthogonal i s) φ)
      = oriented hm.products x f g i s φ := by
  have hp := motion_preserving x (frame i s) (frame_orthogonal i s) hm hw
  have he : ∀ᵐ φ ∂μ.toMeasure, ∀ a : Fin 2,
      probe hm.products f g a (motion x (frame i s) (frame_orthogonal i s) φ) =
        probe hm.products (moved x i s f) (moved x i s g) a φ :=
    ae_all_iff.mpr fun a => motion_probe x i s hm hw a f g
  filter_upwards [he,hp.quasiMeasurePreserving.ae
    (Lp.coeFn_finsetSum Finset.univ (probe hm.products f g)),
    Lp.coeFn_finsetSum Finset.univ
      (probe hm.products (moved x i s f) (moved x i s g))] with φ hφ hu hv
  refine hu.trans (Eq.trans ?_ hv.symm)
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => hφ a

variable [Fintype I] [IsProbabilityMeasure P]

theorem Covariant.affine_pair (hc : Covariant P D x) (hd : Design μ D x r c B M)
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (t : ℝ)
    (i : Fin 4) (s : Bool) (f g : RealTest) (H : Tensor) :
    ⟪affinePlan μ P D M t H, oriented hm.products x f g i s⟫_ℝ =
    ⟪affinePlan μ P D M t (Positive.rotate (Equiv.swap 1 3 i) H),neutral hm.products f g⟫_ℝ := by
  obtain ⟨τ,hτ,ht⟩ := hc i s
  let J := (frame i s)ᵀ * H * frame i s
  have hθ := motion_preserving x (frame i s) (frame_orthogonal i s) hm hw
  obtain ⟨_,h₁⟩ := hd.affine_plan J
  obtain ⟨_,h₂⟩ := hd.affine_plan H
  have he : cubeMatrix (perm i) (flips i s) * J * (cubeMatrix (perm i) (flips i s))ᵀ = H := by
    have hQ := mul_eq_one_comm.mp (frame_orthogonal i s)
    rw [cube_frame]
    unfold J
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hQ,one_mul,Matrix.mul_assoc,hQ,mul_one]
  rw [← frame_polarization]
  symm
  refine (h₁.transform h₂ hm hτ hθ (d := 1) ?_ (motion_neutral x i s hm hw f g) t).trans
    (one_mul _)
  filter_upwards [ht] with a ha φ
  rw [affine,affine,one_mul,ha.affine hθ,he]

theorem Table.Turned.quadratic {θ : Field 2 ≃ᵐ Field 2} {T U : Table I}
    (h : Table.Turned θ (perm 0) (flips 0 true) T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure) {v : Point 2 → Point 2}
    (hv : ContDiff ℝ ∞ v) (h₀ : ℝ) (x : Point 2) (M : ℝ) (φ : Field 2) :
    T.rootRead μ M (Response.Root.correction (Response.Flux.quadratic v x) T.layout h₀ x 0)
      (θ φ) = -1 * U.rootRead μ M
        (Response.Root.correction (Response.Flux.quadratic v x) U.layout h₀ x 0) φ := by
  refine h.rootRead hθ (fun n i _ b => ?_) φ
  let p := Response.Root.points T.layout h₀ x 0 n i
  have he : Response.Root.points U.layout h₀ x 0 n i = Response.Flux.mirror x ∘ p := by
    funext j
    have hj : U.layout.pos (i j) = -T.layout.pos (i j) :=
      (h.pos (i j)).trans (flip_pos _)
    dsimp only [p, Response.Root.points, Function.comp_apply, Response.Flux.mirror]
    rw [hj,smul_neg,two_smul]
    abel
  simp only [flip_sign,flip_relabel,Equiv.coe_refl,Function.id_comp,
    Response.Root.correction,he,Response.Flux.quadratic_odd hv]
  unfold p
  ring

theorem Covariant.quadratic_pair (hc : Covariant P D x) (hm : RegularLaw μ)
    (hw : Reconstructs μ N W) {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v)
    {h : ℝ} (hd : ValidPlan μ D x r c B M L (correction D (Response.Flux.quadratic v x) h x))
    (t : ℝ) (f g : RealTest) :
    let Y := plan μ P D M t (correction D (Response.Flux.quadratic v x) h x)
    ⟪Y, oriented hm.products x f g 0 true⟫_ℝ = -⟪Y,neutral hm.products f g⟫_ℝ := by
  obtain ⟨τ,hτ,ht⟩ := hc 0 true
  have hθ := motion_preserving x (frame 0 true) (frame_orthogonal 0 true) hm hw
  have he := hd.transform hd hm hτ hθ (d := -1)
    (ht.mono fun a ha => ha.quadratic hθ hv h x M)
    (motion_neutral x 0 true hm hw f g) t
  dsimp only
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
