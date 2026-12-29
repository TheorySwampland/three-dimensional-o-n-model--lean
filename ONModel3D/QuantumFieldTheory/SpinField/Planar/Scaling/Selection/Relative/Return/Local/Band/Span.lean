module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Span.Capture
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span.Range

/-! Approximation of all the small point words gives exact surjectivity
on a finite radial band. A single exterior radius suffices for the
finite family that resolves the band. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Meet.Reading Stress
open Letter.Packet.Field
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Stress.Fixed.Construction.Visible.Volume (dense_point)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : ℝ) (N : ℕ)

private theorem direction :
    let := v.system.finite T
    Submodule.span ℝ {w : ↥(cut Q Δ T) | ∃ (k : ℕ) (l : Fin k → Fin 2) (x : Config 2 k),
      Good x ∧ (∀ j, Critical.Interaction.radius (x j) < 1/4) ∧
      (cut Q Δ T).orthogonalProjectionOnto
        (state (magneticExtension (normalizedKernel Q)) Δ l x) = w} = ⊤ := by
  let := v.system.finite T
  let G := magneticExtension (normalizedKernel Q)
  let P := (cut Q Δ T).orthogonalProjectionOnto
  let F := flow G Δ (1/8)
  have ht : UnitRadius (1/8) := by constructor <;> norm_num
  suffices ∀ U : Submodule ℝ (cut Q Δ T),
      (∀ a : Word, P (F (vector G Δ a)) ∈ U) → U = ⊤ by
    apply this
    intro a
    dsimp only [F]
    rw [flow_vector v.system.geometry.conformal v.system.geometry.bounded ht, orbit, scaled, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.length, a.label, (1/8:ℝ) • a.point,
      a.good.shrink ht.1 ht.2, ?_, rfl⟩)
    intro j
    rw [Pi.smul_apply, Geometry.interaction_radius, Geometry.radius_smul ht.1.le]
    linarith [a.inside j]
  intro U hu
  have hsub : Submodule.span ℝ (Set.range (vector G Δ)) ≤ U.comap (P.comp F).toLinearMap := by
    exact Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hu a)
  have hall (x : Space G Δ) : P (F x) ∈ U :=
    closure_minimal (show (Submodule.span ℝ (Set.range (vector G Δ)) : Set (Space G Δ)) ⊆
      (P.comp F) ⁻¹' (U : Set (cut Q Δ T)) from fun _ hx => hsub hx)
      (U.isClosed_of_finiteDimensional.preimage (P.comp F).continuous) (dense_point G Δ x)
  apply top_unique
  intro x _
  obtain ⟨z, _, hz, _⟩ :=
    band_restore v.system.geometry.conformal v.system.geometry.bounded x.property ht
  have h := hall z
  change P (flow G Δ (1/8) z) ∈ U at h
  rw [hz] at h
  simpa only [P, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using h

private def inside : ((↥(box N) → A) → ℝ) →ₗ[ℝ] cut Q Δ T :=
  let := v.system.finite T
  let L := Low.Span.linear v (T := box N) (Radial.interior Q 0 (Model.ball N))
    (fun f => (v.cylinder f).vector v.system)
    (fun f => ⟨(v.cylinder f).mem _ 2, rfl⟩)
  (cut Q Δ T).orthogonalProjectionOnto.toLinearMap.comp
    ((Radial.inward v.system 0 (Model.ball N)).toLinearMap.comp L)

private def outside {S : Finset Site} (hS : Low.distant (screen N) S) :
    ((↥S → A) → ℝ) →ₗ[ℝ] cut Q Δ T :=
  let := v.system.finite T
  let L := Low.Span.linear v (T := S) (Radial.exterior v.system 0 (screen N))
    (fun f => ⟨_, (Low.support v hS f).choose_spec⟩)
    (fun f => ⟨(Low.support v hS f).choose, rfl⟩)
  (cut Q Δ T).orthogonalProjectionOnto.toLinearMap.comp
    ((Radial.outward v.system 0 (screen N)).toLinearMap.comp L)

private theorem outside_enlarge {S U : Finset Site} {hS : Low.distant (screen N) S}
    (hU : Low.distant (screen N) U) (h : S ⊆ U) (f : (↥S → A) → ℝ) :
    ∃ g, outside v T N hU g = outside v T N hS f := by
  let g := fun x => f (project h x)
  refine ⟨g, ?_⟩
  have he (V : Finset Site) (x : ↥V → A) (ω : Field 2) :
      (v.W.sensor.given ω).real (event V x) = probability v.W V x ω := by
    rw [measureReal_def, event, Reference.Sensor.given_cylinder, ENNReal.toReal_ofReal]
    · rfl
    exact Finset.prod_nonneg fun i _ => ((v.W.sensor.read ω i.val).positive (x i)).le
  have hval : Low.value v.W U g = Low.value v.W S f := by
    funext ω
    simp only [Low.value, ← he]
    have hh : Set.MapsTo (project (A := A) h) (Finset.univ : Finset (↥U → A))
        (Finset.univ : Finset (↥S → A)) := fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hh
      (fun x => g x * (v.W.sensor.given ω).real (event U x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← fiber _ h x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by
      rw [show g y = _ from congrArg f (Finset.mem_filter.mp hy).2]
  let := v.system.finite T
  change (cut Q Δ T).orthogonalProjectionOnto (Radial.outward v.system 0 (screen N)
      ⟨_, (Low.support v hU g).choose_spec⟩) = (cut Q Δ T).orthogonalProjectionOnto
        (Radial.outward v.system 0 (screen N) ⟨_, (Low.support v hS f).choose_spec⟩)
  apply congrArg (cut Q Δ T).orthogonalProjectionOnto
  apply congrArg (Radial.outward v.system 0 (screen N))
  apply Subtype.ext
  exact MemLp.toLp_congr (Low.support v hU g).choose (Low.support v hS f).choose
    (.of_forall fun ω => congrFun hval ω)

private def exterior : Submodule ℝ (cut Q Δ T) where
  carrier := {w | ∃ (S : Finset Site) (hS : Low.distant (screen N) S) (g : (↥S → A) → ℝ),
    outside v T N hS g = w}
  zero_mem' := ⟨∅, ⟨Finset.notMem_empty _, fun i h => (Finset.notMem_empty i h).elim⟩,
    0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨S, hS, f, rfl⟩ ⟨U, hU, g, rfl⟩
    have hSU : Low.distant (screen N) (S ∪ U) :=
      ⟨fun h => (Finset.mem_union.mp h).elim hS.1 hU.1,
        fun i h => (Finset.mem_union.mp h).elim (hS.2 i) (hU.2 i)⟩
    obtain ⟨a, ha⟩ := outside_enlarge v T N (hS := hS) hSU Finset.subset_union_left f
    obtain ⟨b, hb⟩ := outside_enlarge v T N (hS := hU) hSU Finset.subset_union_right g
    exact ⟨_, hSU, a + b, by rw [map_add, ha, hb]⟩
  smul_mem' := by
    rintro c _ ⟨S, hS, f, rfl⟩
    exact ⟨_, hS, c • f, map_smul _ _ _⟩

private theorem exact_of_capture (hT : 3 ≤ T) {S : Finset (cut Q Δ T)} {ε : ℝ}
    (h : ∀ U : Submodule ℝ (cut Q Δ T), (∀ x ∈ S, ∃ y ∈ U, ‖y - x‖ < ε) → U = ⊤)
    (hc : ∀ x ∈ S, Captured v T N ε x) : Inner v T ∧ Outer v T := by
  let := v.system.finite T
  have hi : LinearMap.range (inside v T N) = ⊤ := h _ fun x hx => by
    obtain ⟨c, f, hf⟩ := (hc x hx).1
    exact ⟨c • inside v T N f, ⟨c • f, map_smul _ _ _⟩, hf⟩
  have he : exterior v T N = ⊤ := h _ fun x hx => by
    obtain ⟨U, hU, c, g, hg⟩ := (hc x hx).2
    exact ⟨c • outside v T N hU g, ⟨U, hU, c • g, map_smul _ _ _⟩, hg⟩
  constructor
  · intro w hw
    have hm : (⟨w, hw⟩ : cut Q Δ T) ∈ LinearMap.range (inside v T N) :=
      hi.symm ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := hm
    refine ⟨N, f, ?_⟩
    change (cut Q Δ T).orthogonalProjectionOnto ((v.cylinder f).read v.system) = ⟨w, hw⟩ at hf
    have hr := (cut Q Δ T).sub_starProjection_mem_orthogonal ((v.cylinder f).read v.system)
    rw [Submodule.starProjection_apply, hf] at hr
    exact hr
  · intro w hw
    have hm : (⟨w, hw⟩ : cut Q Δ T) ∈ exterior v T N := he.symm ▸ Submodule.mem_top
    obtain ⟨U, hU, g, hg⟩ := hm
    let f : Radial.exterior v.system 0 (screen N) := ⟨_, (Low.support v hU g).choose_spec⟩
    let y := Radial.outward v.system 0 (screen N) f
    change (cut Q Δ T).orthogonalProjectionOnto y = ⟨w, hw⟩ at hg
    have hr := (cut Q Δ T).sub_starProjection_mem_orthogonal y
    rw [Submodule.starProjection_apply, hg] at hr
    exact ⟨⟨screen N, screen_one N, U, hU.1, g, (Low.support v hU g).choose,
      (Low.support v hU g).choose_spec, Submodule.orthogonal_le (band_mono hT) hr⟩, hr⟩

omit N in
theorem full (hT : 3 ≤ T)
    (hr : let := v.system.finite T
      ∀ {k : ℕ} (l : Fin k → Fin 2) {x : Config 2 k}, Good x →
        (∀ j, Critical.Interaction.radius (x j) < 1/4) → ∀ ε > (0 : ℝ),
          ∀ᶠ N : ℕ in atTop, Captured v T N ε ((cut Q Δ T).orthogonalProjectionOnto
            (state (magneticExtension (normalizedKernel Q)) Δ l x))) :
    Inner v T ∧ Outer v T := by
  let := v.system.finite T
  obtain ⟨S, hS, ε, hε, hresolve⟩ := Low.Span.robust _ (direction v T)
  have hw (w) (hw : w ∈ S) : ∀ᶠ N : ℕ in atTop, Captured v T N ε w := by
    obtain ⟨k, l, x, hx, hs, rfl⟩ := hS hw
    exact hr l hx hs ε hε
  obtain ⟨N, hN⟩ := ((eventually_all_finset S).mpr hw).exists
  exact exact_of_capture v T N hT hresolve hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
