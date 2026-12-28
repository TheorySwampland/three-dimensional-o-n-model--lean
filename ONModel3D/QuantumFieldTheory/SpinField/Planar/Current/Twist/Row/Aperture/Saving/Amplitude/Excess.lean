module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition

/-! Compare the two failure sums over available marks and endpoints
with their full contact budgets, using the original time weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Threshold Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

theorem high_sum (ν : State) (V : Contact.Annulus) (j l : ℕ) (τ : ℝ) (N : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        ∑' w, Marked.read (Chosen.graph N) 1 U.1 U.2
          (fun r => if Chosen.Overflow ν V j l τ r then ENNReal.ofReal (1-r x) else 0) w) ≤
      Chosen.highMass ν V N j l τ := by
  unfold Chosen.highMass
  refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_
    (fun x _ => ?_) (fun _ _ _ => zero_le)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  rw [Finset.mul_sum]
  let f : Cell N × Cell N → Site × Site := fun U => (U.1.val,U.2.val)
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  refine Finset.sum_le_sum_of_injOn f hf.injOn ?_ (fun U _ => ?_) (fun _ _ _ => zero_le)
  · intro z hz
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hz
    exact mem_ends hU
  have h : (f U).1 ∈ box N ∧ (f U).2 ∈ box N ∧ x.val ∈ box N :=
    ⟨U.1.property,U.2.property,x.property⟩
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun _ => by rw [Chosen.highWord,dite_eq_left h]

theorem return_sum (ν : State) (V : Contact.Annulus) (N j : ℕ) (a b : ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
      ENNReal.ofReal (Contact.unit ν j) * ∑ U ∈ ends V N j x.val,
        ∑' w, if Contact.Return x.val a b ((U.1.val,U.2.val),w) then
          Marked.read (Chosen.graph N) 1 U.1 U.2 (fun r => ENNReal.ofReal (1-r x)) w else 0) ≤
      ENNReal.ofReal (Contact.returns ν V N j a b) := by
  rw [Contact.returns,ENNReal.ofReal_sum_of_nonneg fun _ _ => Contact.Table.read_nonneg _ _]
  refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_
    (fun x _ => ?_) (fun _ _ _ => zero_le)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  rw [Contact.Table.read,ENNReal.ofReal_toReal (Contact.Table.raw_finite _ _),Contact.Table.raw]
  have h := weighted ν V (j := j) x (fun u => if Contact.Return x.val a b u then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  refine h.ge.trans (tsum_le_tsum fun u => ?_)
  by_cases hu : Contact.Nearby V j x.val u <;> simp [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
