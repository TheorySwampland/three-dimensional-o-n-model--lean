module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Projection

/-! Transport arbitrary finite events. When the event contains
the origin its distinguished letter travels to the origin, so that
the replacement column obeys the same change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference Meet MeasureTheory Filter Stress
open Meet.Restart.Tagged
open Meet.Restart.Tagged.Omit (transform)
open Meet.Reading
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {φ : Group3 →* Equiv.Perm A} {W : Reader A}
    {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

def turn (g : Group3) (S : Finset Site) := S.map (site (g⁻¹).1).toEmbedding

def index (g : Group3) (S : Finset Site) : ↥S ≃ ↥(turn g S) :=
  S.equivMap (site (g⁻¹).1).toEmbedding

theorem index_site (g : Group3) (S : Finset Site) (i : ↥S) :
    site g.1 (index g S i).val = i.val := by
  change (site g.1 * site g.1⁻¹) i.val = _
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

theorem center (g : Group3) {S : Finset Site} (hs : 0 ∈ S) : 0 ∈ turn g S := by
  have h := (index g S ⟨0,hs⟩).property
  change site (g⁻¹).1 0 ∈ turn g S at h
  rwa [Omit.site_zero] at h

def wordMap (φ : Group3 →* Equiv.Perm A) (g : Group3) {S : Finset Site} (x : ↥S → A) :=
  (φ g⁻¹) ∘ x ∘ (index g S).symm

omit [Fintype A] in
theorem wordMap_index (φ : Group3 →* Equiv.Perm A) (g : Group3) {S : Finset Site}
    (x : ↥S → A) (i : ↥S) :
    wordMap φ g x (index g S i) = (φ g).symm (x i) := by
  simp only [wordMap,Function.comp_apply,Equiv.symm_apply_apply,map_inv]
  rfl

omit [Fintype A] in
theorem wordMap_zero (φ : Group3 →* Equiv.Perm A) (g : Group3) {S : Finset Site}
    (hs : 0 ∈ S) (x : ↥S → A) :
    wordMap φ g x ⟨0,center g hs⟩ = (φ g).symm (x ⟨0,hs⟩) := by
  have he : (⟨0,center g hs⟩ : ↥(turn g S)) = index g S ⟨0,hs⟩ :=
    Subtype.ext (Omit.site_zero (g⁻¹).1).symm
  rw [he,wordMap_index]

theorem Almost.column (hw : Almost φ μ W) (g : Group3) {S : Finset Site} (x : ↥S → A) :
    ∀ᵐ ω ∂μ.toMeasure, probability W (turn g S) (wordMap φ g x) (transform g ω) =
      probability W S x ω := by
  filter_upwards [hw] with ω hω
  symm
  refine Fintype.prod_equiv (index g S) _ _ fun i => ?_
  rw [wordMap_index,hω,index_site]

theorem Almost.replace (hw : Almost φ μ W) (V : Field 2 → A → ℝ) (g : Group3)
    {S : Finset Site} (hs : 0 ∈ S) (x : ↥S → A) :
    ∀ᵐ ω ∂μ.toMeasure, inserted W V (turn g S) (center g hs) (wordMap φ g x) (transform g ω) =
      inserted W (pull φ g V) S hs x ω := by
  filter_upwards [hw,hw.column g x] with ω hω hp
  have h₀ := hω g 0 (x ⟨0,hs⟩)
  rw [Omit.site_zero,origin,origin] at h₀
  rw [inserted_eq,inserted_eq,hp,wordMap_zero,h₀,pull]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A}

theorem inner_operator (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (g : Group3) (S : Finset Site) (x : ↥S → A) (F : Hilbert q) :
    ⟪(Hilbert.tests q).word S x,U.operator g F⟫ =
      ⟪(Hilbert.tests q).word (turn g S) (wordMap φ g x),F⟫ := by
  have hm := U.preserves g⁻¹
  have he : U.act g⁻¹ ⁻¹' event S x = event (turn g S) (wordMap φ g x) := by
    rw [Restart.Layer.Cubic.act,hs,hl,Omit.relabel_preimage]
    rfl
  have hi := setIntegral_map (μ := q.toMeasure) (measurable_event S x)
    (f := ⇑(U.operator g F)) (by rw [hm.map_eq]; exact (Lp.memLp _).aestronglyMeasurable)
    hm.measurable.aemeasurable
  rw [hm.map_eq,he] at hi
  refine (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) _).trans
    (hi.trans ((integral_congr_ae (ae_restrict_of_ae ?_)).trans
      (L2.inner_indicatorConstLp_one (measurable_event _ _) (measure_ne_top _ _) _).symm))
  refine (hm.quasiMeasurePreserving.ae_eq_comp (U.operator_ae g F)).trans ?_
  exact .of_forall fun x => congrArg F (U.act_inv g x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
