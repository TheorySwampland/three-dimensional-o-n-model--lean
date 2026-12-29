module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.AffineGram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

/-! The canonical modular motion on a vertical diamond is the transported unit-diamond action. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular
open Critical.Rotation (EnergyPoint)
open Projection (Inside leg)
open Projection.Inversion (TwoPoint ordered region)
open scoped InnerProductSpace Topology

variable {σ : Measure EnergyPoint} {Δ C a b : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : JointField 2 E (Fin 2)}

theorem affine_motion {A : StandardSubspace (Lp ℂ 2 σ)}
    (hA : A.toClosedSubmodule = realWindows σ (Transfer.diamond a b))
    (hclose : closure (Projection.windows (spectralLeg σ) (Transfer.diamond a b)) =
      (realWindows σ (Transfer.diamond a b) : Set (Lp ℂ 2 σ)))
    (hab : 0 < a + b) (ht : TwoPoint J Δ C)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hΔ : 0 ≤ Δ) {f : RealTest} (hf : Inside region f) (s : ℝ) :
    motion A s (spectralLeg σ (affineTest Δ hab f)) =
      spectralLeg σ (affineTest Δ hab (Projection.Shift.action Δ hf s)) := by
  let x (g : RealTest) := spectralLeg σ (affineTest Δ hab g)
  have hx (g : RealTest) (hg : Inside region g) : x g ∈ A.toClosedSubmodule := by
    rw [hA]
    exact windows_subset_realWindows σ _ ⟨affineTest Δ hab g,(affineTest_inside Δ hab g).mpr hg,rfl⟩
  let T := {g : RealTest // Inside region g}
  let e (g : T) : A.toClosedSubmodule.toSubmodule := ⟨x g,hx g g.property⟩
  have he : DenseRange e := by
    intro y
    rw [closure_subtype]
    have hset : Subtype.val '' Set.range e =
        Projection.windows (spectralLeg σ) (Transfer.diamond a b) := by
      ext z
      constructor
      · rintro ⟨_,⟨g,rfl⟩,rfl⟩
        exact ⟨affineTest Δ hab g,(affineTest_inside Δ hab g).mpr g.property,rfl⟩
      · rintro ⟨F,hF,rfl⟩
        obtain ⟨g,hg,rfl⟩ := affineTest_exists Δ hab hF
        exact ⟨e ⟨g,hg⟩,⟨⟨g,hg⟩,rfl⟩,rfl⟩
    rw [hset,hclose,← hA]
    exact y.property
  have hgram (g k : RealTest) (hg : Inside region g) (hk : Inside region k) :
      ⟪x g, x k⟫_ℂ = ∫ p, ordered Δ C g k p := by
    have hg' := (affineTest_inside Δ hab g).mpr hg
    have hk' := (affineTest_inside Δ hab k).mpr hk
    exact ((hleg _ _ hg'.1 hk'.1).2).trans (affine_ordered_integral Δ C hab g k)
  have hnorm (g : RealTest) (hg : Inside region g) :
      ‖x g‖ ^ 2 = ∫ p, Projection.Inversion.density Δ C g p := by
    have hp := (hgram g g hg hg).trans (ht g g hg.1 hg.1).2.symm
    have hn : ‖x g‖ ^ 2 = ‖leg J 0 g‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hp
    exact hn.trans ((ht.quadratic g hg.1).2)
  let v (t : ℝ) := x (Projection.Shift.action Δ hf t)
  have hi (t : ℝ) := Projection.Shift.action_inside Δ hf t
  have hv (t : ℝ) : ‖v t‖ ≤ ‖x f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖x (Projection.Shift.action Δ hf t)‖ ^ 2 ≤ ‖x f‖ ^ 2
    rw [hnorm _ (hi t), hnorm _ hf]
    exact (Projection.Shift.invariant t ht hf).le
  have hentry (g : T) :
      Projection.Scalar.Entry v (e g).val (Projection.Shift.matrix Δ C g.val hf) := by
    refine ⟨Projection.Shift.analytic_matrix ht g.property hf,
      Projection.Shift.continuous_matrix ht hΔ g.property hf,
      Projection.Shift.matrix_bound ht hΔ g.property hf, ?_,
      Projection.Shift.matrix_upper Δ C g.property hf⟩
    intro t
    exact (Projection.Shift.matrix_real Δ C g.val hf t).trans
      (hgram g.val (Projection.Shift.action Δ hf t) g.property (hi t)).symm
  obtain ⟨B,hB,_⟩ := Projection.Scalar.extend (S := A) he (fun t => hx _ (hi t)) hv hentry
  simpa only [v,x,Projection.Shift.action_zero] using (hB.motion_eq s).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
