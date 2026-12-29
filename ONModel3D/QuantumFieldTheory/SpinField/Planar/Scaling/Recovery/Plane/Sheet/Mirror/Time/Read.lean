module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense

/-! Moving test functions and testing the whole-plane projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper level)
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom atom_ae atom_dense timeTranslate timeTranslate_ae)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row hit observed_hit)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2

def translate (m : ℤ) (F : Config → ℂ) : Config → ℂ := F ∘ shift (Pi.single 0 m)

theorem translate_zero (F : Config → ℂ) : translate 0 F = F := by
  funext σ
  change F (shift (Pi.single 0 0) σ) = F σ
  apply congrArg F
  funext x
  simp [shift]

theorem translate_add (m n : ℤ) (F : Config → ℂ) :
    translate m (translate n F) = translate (m+n) F := by
  funext σ
  apply congrArg F
  funext x
  change σ ((Pi.single 0 m : Site) + ((Pi.single 0 n : Site) + x)) = σ (Pi.single 0 (m+n) + x)
  rw [Pi.single_add,add_assoc]

theorem translate_read (m : ℤ) {F : Config → ℂ} {A B : Set Site}
    (hF : Measurable[observed 2 A] F) (h : ∀ x ∈ A, (Pi.single 0 m : Site)+x ∈ B) :
    Measurable[observed 2 B] (translate m F) := by
  apply measurable_observed ((hF.mono (observed_le 2 A) le_rfl).comp (continuous_shift _).measurable)
  intro σ τ hστ
  exact dependsOn_of_observed hF fun x hx => hστ _ (h x hx)

theorem translate_upper {F : Config → ℂ} {c : ℤ}
    (hF : Measurable[observed 2 (upper 0 c)] F) (m : ℤ) :
    Measurable[observed 2 (upper 0 (m+c))] (translate m F) := by
  apply translate_read m hF
  intro x hx
  change c ≤ x 0 at hx
  simpa [upper] using add_le_add_left hx m

theorem translate_lower {F : Config → ℂ} {c : ℤ}
    (hF : Measurable[observed 2 (lower 0 c)] F) (m : ℤ) :
    Measurable[observed 2 (lower 0 (m+c))] (translate m F) := by
  apply translate_read m hF
  intro x hx
  change x 0 ≤ c at hx
  simpa [lower] using add_le_add_left hx m

theorem translate_face {F : Config → ℂ} {c : ℤ}
    (hF : Measurable[observed 2 (level 0 c)] F) (m : ℤ) :
    Measurable[observed 2 (level 0 (m+c))] (translate m F) := by
  apply translate_read m hF
  intro x hx
  change x 0 = c at hx
  simp [level,hx]

theorem readLp_translate {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (m : ℤ) (F : Config → ℂ) {A B : Set Site}
    (hF : Measurable[observed 2 A] F) (hB : Measurable[observed 2 B] (translate m F))
    (hb : Bounded F) :
    readLp ν (translate m F) hB (hb.comp _) = timeTranslate hν m (readLp ν F hF hb) := by
  have hp := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 m)
  exact Lp.ext ((readLp_ae ν _ hB _).trans
    (((timeTranslate_ae hν m _).trans (hp.quasiMeasurePreserving.ae_eq_comp (readLp_ae ν F hF hb))).symm))

theorem project_inner (ν : ProbabilityMeasure Config) (u : Whole ν) (v : Lp ℂ 2 ν.toMeasure) :
    ⟪u,project v⟫ = ⟪u.val,v⟫ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem project_test (ν : ProbabilityMeasure Config) (U : Config → ℂ)
    (hU : Measurable[face] U) (bU : Bounded U) :
    (project (readLp ν U hU bU)).val = readLp ν U hU bU := by
  have h : readLp ν U hU bU ∈ lpMeas ℂ ℂ face 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨U,hU.stronglyMeasurable,readLp_ae ν U hU bU⟩
  exact Submodule.starProjection_eq_self_iff.mpr h

theorem project_one (ν : ProbabilityMeasure Config) {A : Set Site}
    (h : Measurable[observed 2 A] (fun _ : Config => (1 : ℂ)))
    (hb : Bounded (fun _ : Config => (1 : ℂ))) :
    project (readLp ν _ h hb) = UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure := by
  let v := UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure
  have he : readLp ν _ h hb = v.val := Lp.ext ((readLp_ae ν _ h hb).trans
    (UniqueCFT.Entropy.Planar.vacuum_ae face ν.toMeasure).symm)
  rw [he,project]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

theorem readLp_inner (ν : ProbabilityMeasure Config) (U V : Config → ℂ)
    {A B : Set Site} (hU : Measurable[observed 2 A] U) (hV : Measurable[observed 2 B] V)
    (bU : Bounded U) (bV : Bounded V) :
    ⟪readLp ν U hU bU,readLp ν V hV bV⟫ = ∫ σ, star (U σ) * V σ ∂ν.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [readLp_ae ν U hU bU,readLp_ae ν V hV bV] with σ hu hv
  rw [hu,hv,RCLike.inner_apply',starRingEnd_apply]

theorem project_ext (ν : ProbabilityMeasure Config) {x y : Whole ν}
    (h : ∀ F : Config → ℂ, ∀ (hm : Measurable[face] F) (hb : Bounded F),
      ⟪project (readLp ν F hm hb),x⟫ = ⟪project (readLp ν F hm hb),y⟫) : x = y := by
  let seeds : Set (Whole ν) := {v | ∃ (s : Finset Bit) (a : Row s), atom ν a = v}
  let K : Submodule ℂ (Whole ν) := ℂ ∙ (x-y)
  have hs : Submodule.span ℂ seeds ≤ Kᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨s,a,rfl⟩
    change atom ν a ∈ (ℂ ∙ (x-y))ᗮ
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right]
    let F : Config → ℂ := (hit a).indicator (fun _ => (1:ℂ))
    have hm : Measurable[face] F := measurable_const.indicator (observed_hit a)
    have hb : Bounded F := ⟨1,fun σ => by
      by_cases hσ : σ ∈ hit a <;> simp [F,hσ]⟩
    have he : project (readLp ν F hm hb) = atom ν a := by
      apply Subtype.ext
      rw [project_test ν F hm hb]
      exact Lp.ext ((readLp_ae ν F hm hb).trans (atom_ae ν a).symm)
    rw [← he,h F hm hb,sub_self])
  have ht := Submodule.topologicalClosure_minimal _ hs (Submodule.isClosed_orthogonal K)
  rw [show (Submodule.span ℂ seeds).topologicalClosure = ⊤ from atom_dense ν] at ht
  have hz : x-y ∈ Kᗮ := ht Submodule.mem_top
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
