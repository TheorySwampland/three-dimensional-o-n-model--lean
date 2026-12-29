module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Compose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One reflected image of a table before any price is used. The second
factor is the reflected norm of one more image, whose motion does not
depend on the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric Matrix
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The product of two norms before any price is used. The second motion
only depends on the first one and on the plane. -/
theorem crossing_pair (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} (hS : IsRawField F) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν F p) {Δ : ℝ}
    (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    {h : Motion} {c : Point 2} {r S : ℝ} (d : Crossing h c r S) :
    ∃ (g : Motion) (t : ℝ), g.map c = 0 ∧ Far g c r 1024 ∧ 16 * (g.weight c * r) < t ∧
      ∀ {Z : Table}, Z ∈ Clean (Inner c r) →
        value (normalizedKernel Q) (act Δ h Z * reflect (h.weight c * S) (act Δ h Z))^2 ≤
          value (normalizedKernel Q) (Z * act Δ (sphere c (S/2) (half_pos d.positive)) Z) *
            value (normalizedKernel Q) (act Δ g Z * reflect t (act Δ g Z)) := by
  obtain ⟨g,v,hg₀,hgf,hg,hgs⟩ := d.compose
  refine ⟨g,(-1)*(S/2)/2 + v 2,hg₀,hgf,hgs,?_⟩
  intro Z hZ
  let K := normalizedKernel Q
  let s := h.weight c * S
  have hS' := d.positive
  have hρ := half_pos hS'
  have hσ : (-1:ℝ)^2 = 1 := by norm_num
  have hball {x : Point 2} (hx : x ∈ Inner c r) : radius (x - c) ≤ S/2 := by
    linarith only [hx.2,d.low,d.size]
  have hne {x : Point 2} (hx : x ∈ Inner c r) : x ≠ h.pole :=
    (d.point ((hball hx).trans (half_le_self hS'.le))).1
  have hp₁ : h.pole ∉ Inner c r := fun hx => hne hx rfl
  let Y := act Δ h Z
  have hY : Y ∈ Clean (h.map '' Inner c r) := clean_act h hZ hp₁
  let A := reflect s Y
  have hA : A ∈ Clean (turn s '' (h.map '' Inner c r)) := clean_reflect s hY
  have hAb : h.inverse.pole ∉ turn s '' (h.map '' Inner c r) := by
    rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact (d.outside (hball hx)).1 he
  have hYb : h.inverse.pole ∉ h.map '' Inner c r := by
    rintro ⟨x,hx,he⟩
    exact Motion.map_ne (hne hx) he
  let G := act Δ h.inverse A
  have hG : G ∈ Clean (Outer c (S/2)) := by
    refine clean_mono ?_ (clean_act h.inverse hA hAb)
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    have := (d.outside (hball hx)).2
    change S/2 < radius _
    linarith only [this,hS']
  have hZ' : Z ∈ Clean (Inner c (S/2)) := clean_mono (inner_mono (by
    linarith only [d.low,d.size])) hZ
  have hback : act Δ h.inverse Y = Z := by
    change act Δ h.inverse (act Δ h Z) = Z
    rw [act,act,push_push]
    refine push_id hZ (fun x hx => Motion.inverse_map (hne hx)) fun x hx => ?_
    have h₁ := Motion.weight_pos (hne hx)
    have h₂ := Motion.weight_pos (h := h.inverse) (Motion.map_ne (hne hx))
    rw [← Real.mul_rpow h₁.le h₂.le,mul_comm,Motion.inverse_weight (hne hx),Real.one_rpow]
  have hd₁ : Disjoint (h.map '' Inner c r) (turn s '' (h.map '' Inner c r)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
    have h₁ := (d.outside (hball hy)).2
    change turn (h.weight c * S) (h.map y) = h.map x at he
    rw [he,Motion.inverse_map (hne hx)] at h₁
    linarith only [h₁,hball hx,hS']
  have hstart : value K (Y * A) = value K (Z * G) := by
    rw [← value_act hK h.inverse (clean_mul hY hA hd₁) (by
      rintro (hh | hh)
      · exact hYb hh
      · exact hAb hh),map_mul,hback]
  let W := act Δ (sphere c (S/2) hρ) G
  have hGc : ∀ x ∈ Outer c (S/2), x ≠ c := fun x hx => outer_ne hρ hx
  have hW : W ∈ Clean (Inner c (S/2)) := by
    refine clean_mono ?_ (clean_act _ hG fun hh => hGc _ hh rfl)
    rintro _ ⟨x,hx,rfl⟩
    exact sphere_outer hρ hx
  have hWG : act Δ (sphere c (S/2) hρ) W = G := act_twice hρ hGc hG
  have hCS := sphere_cauchy hν hS hp hQ hK hρ hZ' hW
  rw [hWG] at hCS
  rw [hstart]
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  swap
  · rw [value_face hK hρ (one_pow 2) side_inner hZ' hZ']
    exact positive_below hν hS hp hQ (clean_act _ hZ' fun hh => side_inner.pole hρ (one_pow 2) hh rfl)
      (face_side hρ (one_pow 2) fun x hx =>
        ⟨side_inner.pole hρ (one_pow 2) hx,(side_inner x hx).2⟩)
  rw [mul_comm W G]
  change value K (G * act Δ (sphere c (S/2) hρ) G) ≤ _
  rw [value_face hK hρ hσ (side_outer hρ) hG hG]
  let f := face c (S/2) (-1) hρ
  have himg : place v (act Δ f G) = act Δ g Z := by
    change push _ _ (push _ _ (push _ _ (push _ _ (push _ _ Z)))) = push _ _ Z
    rw [push_push,push_push,push_push,push_push]
    refine push_congr hZ (fun x hx => ?_) fun x hx => ?_
    · exact (hg x (hball hx)).2.1.symm
    · obtain ⟨h₁,_,h₃⟩ := hg x (hball hx)
      have hw₁ := Motion.weight_pos (hne hx)
      have hw₂ := Motion.weight_pos (h := h.inverse) (d.outside (hball hx)).1
      have hw₃ := Motion.weight_pos (h := f) h₁
      rw [h₃,Real.mul_rpow hw₃.le (mul_pos hw₂ hw₁).le,Real.mul_rpow hw₂.le hw₁.le]
      simp only [mul_one]
      ring
  have hfG : act Δ f G ∈ Clean (f.map '' Outer c (S/2)) :=
    clean_act f hG fun hh => (side_outer hρ).pole hρ hσ hh rfl
  have hdis : Disjoint (f.map '' Outer c (S/2)) (turn (-1*(S/2)/2) '' (f.map '' Outer c (S/2))) := by
    have hb := face_side (c := c) hρ hσ (U := Outer c (S/2)) fun x hx =>
      ⟨(side_outer hρ).pole hρ hσ hx,(side_outer hρ x hx).2⟩
    refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
    have h₁ := hb x hx
    have h₂ := hb y hy
    rw [← he,turn_height] at h₁
    linarith only [h₁,h₂]
  rw [← value_place hK v (clean_mul hfG (clean_reflect _ hfG) hdis),map_mul,place_reflect,himg]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
