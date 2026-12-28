module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A single annular template and its dilations. Scalar products
at just the unit radius, at twice that radius and at one transverse
translate replace an entire continuum profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

structure Shape (A : Annulus) (Q : FieldLaw 2) (Δ k : ℝ) : Prop where
  scales : Scales Q Δ
  inner : ∀ (a : Spacing) m, A.inner a.val m = resize Δ a (A.inner 1 m)
  outer : ∀ (a : Spacing) m, A.outer a.val m = resize Δ a (A.outer 1 m)
  aligned : A.Aligned Q 1
  positive : ∀ hQ : Collision.HasProducts Q, A.Positive hQ
  adjacent : Tendsto (fun m => ⟪probe Q (A.outer 1 m),probe Q (A.outer 2 m)⟫_ℝ) atTop (𝓝 k)

/-- The absolute calibration is needed for the ratio of the heat unit
to the wall norm, separately from scaling of the heat unit itself. -/
def Calibrated (A : Annulus) (Q : FieldLaw 2) (k : ℝ) : Prop :=
  Tendsto (fun m =>
    ⟪probe Q (A.outer 1 m),probe Q (across (A.outer 1 m))⟫_ℝ) atTop (𝓝 (k^4))

def overlap (A : Annulus) (Q : FieldLaw 2) (a : ℝ) :=
  ⟪A.sphere Q 1,A.sphere Q a⟫_ℝ

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {Δ k a b : ℝ} (h : Shape A Q Δ k)
include h

theorem Shape.align (ha : 0 < a) : A.Aligned Q a := by
  let r : Spacing := ⟨a,ha⟩
  constructor
  · refine h.aligned.norm_sq.congr fun m => ?_
    rw [h.outer r,← action_probe h.scales,LinearIsometry.norm_map]
  refine h.aligned.mixed.congr fun m => ?_
  rw [h.inner r,h.outer r,resize_inner h.scales]

theorem Shape.converges (hν : IsFreeBoundaryState betaChi ν) (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (ht : A.Transfer ν hS f hup) : A.Converges Q := by
  obtain ⟨H,hH,ho,hc'⟩ := h.positive (NonGaussian.Pairing.integrableWords_of_limit hc)
  have hz := (ht.strong_of_pair_at hν hu hc.1 h.aligned zero_lt_one (strong_pair hS H hc)
    (fun i => near_pair_nonneg hν hS f (hup i) hH ho) hc').1
  intro a ha
  let r : Spacing := ⟨a,ha⟩
  refine tendsto_nhds_limUnder ⟨action h.scales r (A.sphere Q 1),?_⟩
  refine (((action h.scales r).continuous.tendsto _).comp hz).congr fun m => ?_
  rw [Function.comp_apply,action_probe,h.outer r]

theorem Shape.product (hl : A.Converges Q) (ha : 0 < a) (hb : 0 < b) :
    ⟪A.sphere Q a,A.sphere Q b⟫_ℝ = overlap A Q (b/a) := by
  let r : Spacing := ⟨a,ha⟩
  let s : Spacing := ⟨b/a,div_pos hb ha⟩
  have he : Dilation.mesh s r = (⟨b,hb⟩ : Spacing) := Subtype.ext (div_mul_cancel₀ _ ha.ne')
  refine tendsto_nhds_unique_of_eventuallyEq ((hl ha).inner (hl hb))
    ((hl zero_lt_one).inner (hl (div_pos hb ha))) (Eventually.of_forall fun m => ?_)
  have ht : A.outer b m = resize Δ r (A.outer (b/a) m) := by
    rw [h.outer (⟨b,hb⟩ : Spacing),← he,resize_mul,← h.outer s]
  dsimp only
  rw [ht,h.outer r,resize_inner h.scales]

theorem Shape.sphere_action (hl : A.Converges Q) (r : Spacing) (ha : 0 < a) :
    action h.scales r (A.sphere Q a) = A.sphere Q (a * r.val) := by
  let t : Spacing := ⟨a,ha⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    (((action h.scales r).continuous.tendsto _).comp (hl ha))
    (hl (mul_pos ha r.property)) (Eventually.of_forall fun m => ?_)
  dsimp only [Function.comp_apply]
  rw [action_probe,h.outer t,← resize_mul]
  exact congrArg (probe Q) (h.outer (Dilation.mesh t r) m).symm

theorem Shape.adjacent_eq (hl : A.Converges Q) : overlap A Q 2 = k :=
  tendsto_nhds_unique ((hl zero_lt_one).inner (hl zero_lt_two)) h.adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
