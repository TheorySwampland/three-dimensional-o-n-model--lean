module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Jump

/-! At one conformal magnetic cluster, a local tensor in the full
spin-two representation has a strict gain in its reflected secant.
Neither a full scaling limit nor a prescribed radial multiplicity
is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus.Symmetry (pull)
open Visible.Spin (Family)
open scoped RealInnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    (ho : OrthogonalLaw (normalizedLaw Q))

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (R : Spacing) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧ ∀ (b : Spacing), b.val < c →
      ∀ (X : Family (Ambient Q)) (B : ℝ), (∀ i j, X i j ∈ interior Q 0 b) →
      (∀ i j, ‖X i j‖ ≤ B) → (∀ i j, X i j = X j i) → (∑ i, X i i) = 0 →
      (∀ O : Tensor, ∀ hO : O.transpose * O = 1, ∀ i j,
        turn s hw hO (X i j) = Parity.rotate O X i j) →
      (∀ d : Fin 2, ∀ i j, pull s ho (color d) (X i j) = X i j) →
      ∀ j, ∀ᶠ h : ℝ in 𝓝[>] 0,
        Real.sqrt |⟪jump s X j h,plane s hw 2 R.val (jump s X j h)⟫| ≤
          h * ((C * b.val ^ (3+δ) + C * h) * B) := by
  obtain ⟨u,hu⟩ := Insertion.Radial.exists_regular
  let a : Spacing := ⟨u,hu.radius.1⟩
  let r : Spacing := ⟨R.val*u,mul_pos R.property hu.radius.1⟩
  let c : Spacing := ⟨r.val*u,mul_pos r.property hu.radius.1⟩
  have ha : Insertion.Radial.Regular a.val := hu
  have hr : r.val = R.val * a.val := rfl
  have he : c.val = r.val * a.val := rfl
  have hcr : c.val ≤ r.val := mul_le_of_le_one_right r.property.le hu.radius.2
  have hrR : r.val ≤ R.val := mul_le_of_le_one_right R.property.le hu.radius.2
  obtain ⟨δ,D,hδ,_,hd⟩ := order s hw ho hν hS hp hQ hs hc R r ha

  let C := max 1 (max D (price Q Δ R r ha))
  have hD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hP : price Q Δ R r ha ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ,C,c.val,hδ,zero_lt_one.trans_le (le_max_left ..),c.property,?_⟩
  intro b hb X B hl hn hv ht hm hi j
  have hy := hd b (hb.le.trans hcr) X B hl hn hv ht hm hi j
  have hB := (norm_nonneg _).trans (hn 0 0)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr hb))] with h hh hh'
  have hh₀ : 0 ≤ h := (show 0 < h from hh).le
  have hh₁ : b.val + h ≤ c.val := (add_comm _ _).trans_le (le_sub_iff_add_le.mp hh'.le)
  have hu' := jump_error s ha X j hr he hl hn hh₀ hh₁
  refine (jump_plane s hw X j hl hh₀ ((hh₁.trans hcr).trans hrR)).trans
    ((norm_le_norm_sub_add ..).trans (add_le_add (d := h * (D * b.val ^ (3+δ) * B))
      hu' ?_) |>.trans ?_)
  · rw [norm_smul,Real.norm_of_nonneg hh₀]
    exact mul_le_mul_of_nonneg_left hy hh₀
  calc
    _ ≤ C * B * h ^ 2 + h * (C * b.val ^ (3+δ) * B) := by
      gcongr
      exact Real.rpow_nonneg b.property.le _
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
