module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support

/-! Linearity of finite table readings on either side of one sphere.
A larger exterior table may ignore any extra distant sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span

open Critical MeasureTheory Reference Meet.Reading
open Stress
open Equator.Rigid (normalizedLaw)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) (N : ℕ)

def linear {T : Finset Site} (V : Submodule ℝ (Radial.Ambient Q))
    (u : ((↥T → A) → ℝ) → V)
    (h : ∀ f, ∃ p : MemLp (value v.W T f) 2 (normalizedLaw Q).toMeasure,
      (u f).val = p.toLp _) : ((↥T → A) → ℝ) →ₗ[ℝ] V where
  toFun := u
  map_add' f g := by
    obtain ⟨p,hp⟩ := h f
    obtain ⟨q,hq⟩ := h g
    obtain ⟨r,hr⟩ := h (f+g)
    apply Subtype.ext
    rw [Submodule.coe_add,hr,hp,hq,← p.toLp_add q]
    apply MemLp.toLp_congr
    exact .of_forall fun ω => by
      simp only [value,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    obtain ⟨p,hp⟩ := h f
    obtain ⟨q,hq⟩ := h (c • f)
    apply Subtype.ext
    rw [Submodule.coe_smul,hq,hp,RingHom.id_apply,← p.toLp_const_smul c]
    apply MemLp.toLp_congr
    exact .of_forall fun ω => by
      simp only [value,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def inside : ((↥(box N) → A) → ℝ) →ₗ[ℝ] band Q Δ :=
  let := v.system.finite 3
  let L := linear v (T := box N) (Radial.interior Q 0 (Model.ball N))
    (fun f => (v.cylinder f).vector v.system)
    (fun f => ⟨(v.cylinder f).mem _ 2,rfl⟩)
  (band Q Δ).orthogonalProjectionOnto.toLinearMap.comp
    ((Radial.inward v.system 0 (Model.ball N)).toLinearMap.comp L)

def outside {T : Finset Site} (ht : distant (Model.ball N) T) :
    ((↥T → A) → ℝ) →ₗ[ℝ] band Q Δ :=
  let := v.system.finite 3
  let L := linear v (T := T) (Radial.exterior v.system 0 (Model.ball N))
    (fun f => ⟨_,(support v ht f).choose_spec⟩) (fun f => ⟨(support v ht f).choose,rfl⟩)
  (band Q Δ).orthogonalProjectionOnto.toLinearMap.comp
    ((Radial.outward v.system 0 (Model.ball N)).toLinearMap.comp L)

theorem enlarge {T S : Finset Site} {ht : distant (Model.ball N) T}
    (hs : distant (Model.ball N) S) (h : T ⊆ S) (f : (↥T → A) → ℝ) :
    ∃ g, outside v N hs g = outside v N ht f := by
  let g := fun x => f (project h x)
  refine ⟨g,?_⟩
  have he (U : Finset Site) (x : ↥U → A) (ω : Field 2) :
      (v.W.sensor.given ω).real (event U x) = probability v.W U x ω := by
    rw [measureReal_def,event,Reference.Sensor.given_cylinder,ENNReal.toReal_ofReal]
    · rfl
    exact Finset.prod_nonneg fun i _ => ((v.W.sensor.read ω i.val).positive (x i)).le
  have hval : value v.W S g = value v.W T f := by
    funext ω
    simp only [value,← he]
    have hh : Set.MapsTo (project (A := A) h) (Finset.univ : Finset (↥S → A))
        (Finset.univ : Finset (↥T → A)) := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hh
      (fun x => g x * (v.W.sensor.given ω).real (event S x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← fiber _ h x,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by
      rw [show g y = _ from congrArg f (Finset.mem_filter.mp hy).2]
  let := v.system.finite 3
  change (band Q Δ).orthogonalProjectionOnto (Radial.outward v.system 0 (Model.ball N)
      ⟨_,(support v hs g).choose_spec⟩) = (band Q Δ).orthogonalProjectionOnto
        (Radial.outward v.system 0 (Model.ball N) ⟨_,(support v ht f).choose_spec⟩)
  apply congrArg (band Q Δ).orthogonalProjectionOnto
  apply congrArg (Radial.outward v.system 0 (Model.ball N))
  apply Subtype.ext
  exact MemLp.toLp_congr (support v hs g).choose (support v ht f).choose
    (.of_forall fun ω => congrFun hval ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Span
end
