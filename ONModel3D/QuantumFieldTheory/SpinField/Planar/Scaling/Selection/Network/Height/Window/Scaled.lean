module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! An inner reading at one scale is paired with an outer reading at a
larger scale of the same lattice. With the ratio fixed, the pairing
converges to a matrix element of the radial flow at the cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical Critical.Interaction MeasureTheory Filter NonGaussian QFTInfra.Foundation
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit axialUnit_limit Growth
  normalized_twoPoint)
open Letter.Packet.Field.Radial
open Letter.Packet.Field.Plane (chamber remote scales)
open Recovery.Layer.Match.Sphere (unit)
open Recovery.Plane (exists_realization pairing)
open Recovery.Separation.Transfer (Square)
open Thermal.Bond.Single (action reciprocalScale preserves)
open Eliminate (step)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {a : ℕ → Spacing} {V : Set (Point 2)}

private theorem in_measure {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ} {κ : ℕ → ℝ} (hf : ∀ n, Measurable (f n))
    (h : TendstoInMeasure ρ f atTop g) (hκ : Tendsto κ atTop (𝓝 1)) (c : ℝ) :
    TendstoInMeasure ρ (fun n ξ => κ n * (c * f n ξ)) atTop (fun ξ => c * g ξ) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (((hf n).const_mul c).const_mul (κ n)).aestronglyMeasurable).mpr fun u hu => ?_
  obtain ⟨v,hv,he⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (hf n).aestronglyMeasurable).mp h u hu
  refine ⟨v,hv,he.mono fun ξ hξ => ?_⟩
  have ht := (hκ.comp (hu.comp hv).tendsto_atTop).mul (hξ.const_mul c)
  rw [one_mul] at ht
  exact ht

/-- Changing the spacing of the lattice field is a dilation of the
field followed by a change of its unit. -/
theorem field_mesh (hS : IsRawField S) (z : Spacing → Spacing) (Δ : ℝ) (t a : Spacing)
    (σ : SpinConfiguration 2) (f : SpinTest 2) :
    Recovery.Strong.Mesh.field S z (Dilation.mesh t a) σ f =
      (z (Dilation.mesh t a)).val * t.val^Δ / (z a).val *
        Thermal.Bond.Single.field Δ (reciprocalScale t) (Recovery.Strong.Mesh.field S z a σ) f := by
  have ht : 0 < t.val := t.property
  have hz : (z a).val ≠ 0 := (z a).property.ne'
  change (z (Dilation.mesh t a)).val * S (Dilation.mesh t a) σ f = _ *
    ((t.val⁻¹)^(Δ-3) * ((z a).val * S a σ (Dilation.pull (reciprocalScale (reciprocalScale t)) f)))
  have he : reciprocalScale (reciprocalScale t) = t := Subtype.ext (inv_inv _)
  have hp : t.val^Δ * (t.val⁻¹)^(Δ-3) = t.val^3 := by
    rw [Real.inv_rpow ht.le,← Real.rpow_neg ht.le,← Real.rpow_add ht,
      show Δ + -(Δ-3) = ((3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  rw [Dilation.raw hS,he,← hp]
  field_simp

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))

include hν hS hp hw hQ s ha hl

theorem unit_limit (t : Spacing) :
    Tendsto (fun i => (axialUnit hν (Dilation.mesh t (a i))).val * t.val^Δ /
      (axialUnit hν (a i)).val) atTop (𝓝 1) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  have hs : Scales Q Δ := Meet.Restart.scales s.covariance
  have ht : 0 < t.val := t.property
  have h := (Mobius.Table.dilate_unit hν hS hp hw hQ
    (normalized_twoPoint hν hS hp hQ hu hs) ha hl (inv_pos.mpr ht)).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun i => ?_
  have he : (⟨(t.val⁻¹)⁻¹,inv_pos.mpr (inv_pos.mpr ht)⟩ : Spacing) = t := Subtype.ext (inv_inv _)
  rw [he,inv_div,Real.inv_rpow ht.le,div_mul_eq_div_div,div_inv_eq_mul]

theorem scaled_limit {c t : Spacing} (hc : c.val ≤ 1) (ht : t.val ≤ 1)
    (X : readings (chamber 0 c)) (Y : readings (remote 0 unit)) :
    Tendsto (fun i => ∫ σ, (outside hS (axialUnit hν) (Dilation.mesh t (a i)) Y).val σ *
        X.val (Recovery.Strong.Mesh.field S (axialUnit hν) (a i) σ) ∂ν.toMeasure) atTop
      (𝓝 ⟪outer s Y,step Q Δ t.val (inner s hc X)⟫) := by
  let z := axialUnit hν
  let R := reciprocalScale t
  let D := Thermal.Bond.Single.field Δ R
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)).1
  have hd : MeasurePreserving D (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
    preserves (scales s) R
  obtain ⟨ρ,hρ,π,G,q⟩ := exists_realization (ν := ν) hS hv
  have hm (n) : Measurable (Recovery.Strong.Mesh.field S z (Dilation.mesh t (a n))) :=
    (lattice_scaled hS z _).1
  have hG : Measurable (D ∘ G) := hd.measurable.comp q.field.measurable
  have hlim (f : SpinTest 2) : TendstoInMeasure ρ
      (fun n ξ => Recovery.Strong.Mesh.field S z (Dilation.mesh t (a n)) (π n ξ) f) atTop
      (fun ξ => (D ∘ G) ξ f) := by
    have h := in_measure (fun n => ((continuous_eval_const _).measurable.comp
      ((q.measurable n).comp (q.mesh n).measurable)))
      (q.limit (Dilation.pull (reciprocalScale R) f)) (unit_limit hν hS hp hw hQ s ha hl t)
      (R.val^(Δ-3))
    refine h.congr_left fun n => .of_forall fun ξ => ?_
    exact (field_mesh hS z Δ t (a n) (π n ξ) f).symm
  have hy : Square ρ (fun n => (Y.val ∘ Recovery.Strong.Mesh.field S z (Dilation.mesh t (a n))) ∘ π n)
      (Y.val ∘ D ∘ G) :=
    ⟨memLp Y ρ hG,fun n => memLp Y ρ ((hm n).comp (q.mesh n).measurable),
      Y.property.2.2 _ ρ _ _ (fun n => (hm n).comp (q.mesh n).measurable) hG hlim⟩
  have hx := coupled z q X
  have hlim' := pairing hy hx
  have hi : (∫ ξ, (Y.val ∘ D ∘ G) ξ * (X.val ∘ G) ξ ∂ρ) =
      ⟪outer s Y,step Q Δ t.val (inner s hc X)⟫ := by
    rw [← pair_dilate s hc ht X Y,L2.inner_def]
    have hm' : Measurable (fun ω => Y.val (D ω) * X.val ω) :=
      ((measurable Y).comp hd.measurable).mul (measurable X)
    have he := integral_map q.field.measurable.aemeasurable
      (hm'.aestronglyMeasurable (μ := ρ.map G))
    rw [q.field.map_eq] at he
    refine he.symm.trans (integral_congr_ae ?_)
    have h₁ := (Lp.coeFn_compMeasurePreserving (ambient Q _ Y) hd).trans
      (hd.quasiMeasurePreserving.ae_eq_comp (ambient_ae Q Y))
    filter_upwards [h₁,ambient_ae Q X] with ω hω hω'
    change Y.val (D ω) * X.val ω = ⟪action (scales s) R (ambient Q _ Y) ω,ambient Q _ X ω⟫
    rw [hω',show action (scales s) R (ambient Q _ Y) ω = Y.val (D ω) from hω,Real.inner_apply]
  rw [← hi]
  refine hlim'.congr fun n => ?_
  have hm' : Measurable (fun σ => Y.val (Recovery.Strong.Mesh.field S z (Dilation.mesh t (a n)) σ) *
      X.val (Recovery.Strong.Mesh.field S z (a n) σ)) :=
    ((measurable Y).comp (hm n)).mul ((measurable X).comp (q.measurable n))
  have he := integral_map (q.mesh n).measurable.aemeasurable
    (hm'.aestronglyMeasurable (μ := ρ.map (π n)))
  rw [(q.mesh n).map_eq] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
