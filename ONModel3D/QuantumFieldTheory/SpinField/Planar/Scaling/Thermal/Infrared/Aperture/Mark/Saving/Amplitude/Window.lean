module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Price

/-! Reindex the actual marked table over the endpoint pairs in the
finite graph. No inclusion of the whole endpoint window in the graph
is required, since labels outside the graph have zero mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude

open NonGaussian Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

variable {N j : ℕ} {V : Contact.Annulus} {x : Site}

private theorem mem_ends {U : Cell N × Cell N} (h : U ∈ ends V N j x) :
    (U.1.val,U.2.val) ∈ Scaling.Thermal.Length.ends (V.a/2) (V.A+V.a/2) j x := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  obtain ⟨_,ha',ha''⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hb',hb''⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha',hb'⟩,ha'',hb''⟩

theorem weighted (V : Contact.Annulus) {N j : ℕ} (x : Cell N)
    (F : Contact.Leg N → ℝ≥0∞) :
    (∑' u, if Contact.Nearby V j x.val u then F u * (Mark.marked τ N j x.val).value u
        else 0) =
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        ∑' w, F ((U.1.val,U.2.val),w) *
          Marked.read (Clock.graph τ N) 1 U.1 U.2
            (fun q => ENNReal.ofReal (1-q x)) w := by
  let f : Cell N × Cell N → Site × Site := fun U => (U.1.val,U.2.val)
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [tsum_prod',tsum_eq_sum (s := (ends V N j x.val).image f)]
  · rw [Finset.sum_image hf.injOn,Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hu := mem_ends hU
    have hw : f U ∈ Contact.window j := (Finset.mem_filter.mp hu).1
    have he : (f U).1 ∈ box N ∧ (f U).2 ∈ box N ∧ x.val ∈ box N :=
      ⟨U.1.property,U.2.property,x.property⟩
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    have hn : Contact.Nearby V j x.val (f U,w) := hu
    rw [ite_eq_left hn]
    simp only [Mark.marked,ite_eq_left hw,Mark.markedWord,dite_eq_left he]
    exact mul_left_comm ..
  intro e he
  by_cases hu : e ∈ Scaling.Thermal.Length.ends (V.a/2) (V.A+V.a/2) j x.val
  · have hn : ¬ (e.1 ∈ box N ∧ e.2 ∈ box N ∧ x.val ∈ box N) := by
      rintro ⟨ha,hb,_⟩
      obtain ⟨hw,hu,hv⟩ := Finset.mem_filter.mp hu
      obtain ⟨hi,hk⟩ := Finset.mem_product.mp hw
      apply he
      exact Finset.mem_image.mpr ⟨(⟨e.1,ha⟩,⟨e.2,hb⟩),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hv⟩⟩,rfl⟩
    simp only [Mark.marked,Mark.markedWord,dite_eq_right hn,mul_zero,ite_self,tsum_zero]
  simp [Contact.Nearby,hu]

theorem nearby_read (V : Contact.Annulus) {N j : ℕ} (x : Cell N) :
    ENNReal.ofReal ((Mark.marked τ N j x.val).read (Contact.Nearby V j x.val)) =
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        ∑' w, Marked.read (Clock.graph τ N) 1 U.1 U.2
          (fun q => ENNReal.ofReal (1-q x)) w := by
  rw [Contact.Table.read,ENNReal.ofReal_toReal (Contact.Table.raw_finite _ _)]
  simpa only [Contact.Table.raw,one_mul] using weighted τ V (j := j) x (fun _ => 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude
