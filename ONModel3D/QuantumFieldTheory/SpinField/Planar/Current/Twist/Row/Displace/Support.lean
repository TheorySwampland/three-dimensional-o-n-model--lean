module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Graph

/-! Local comparison survives identification, erasing the field
vertex, and projection into a sufficiently large periodic box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open Scaling.Thermal Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (region region_mono mem_region)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Arrival (cube place)
open Weak (ghost)

variable {I E : Type} [Fintype I] [Fintype E]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {Z Z' : Finset Site} {β : Band} {N : ℕ} {w : Site}

theorem Comparison.restrict (h : Comparison g q P β Z) (hz : Z' ⊆ Z)
    {u : I → ℝ} (hu : u ≤ q) : Comparison g u P β Z' := by
  intro z R t ht hr v hv hv'
  exact h z R t ht (hr.trans hz) v hv (hv'.trans hu)

theorem Comparison.identified (π : ↥(box N) → I) (hq : q ≤ 1)
    (hz : ∀ x ∈ Z, w+x ∈ box N) :
    Comparison (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π)
      q (π ∘ place N w) β Z := by
  intro z R t ht hr u hu huq hf x hx y hy
  have h₀ (i : Site) (hi : i ∈ region z R) : (place N w i).val = w+i := by
    rw [place,dite_eq_left (hz _ (hr hi))]
  have hc : Linear.Clear (u ∘ π) (w+z) R := by
    refine ⟨fun i => hu _,fun i => (huq.trans hq) _,?_,?_⟩
    · intro i hi
      rw [add_assoc]
      exact hz _ (hr (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    intro i hi
    have hv : i.val-w ∈ region z R := by
      rw [mem_region,sub_sub]
      exact hi
    have he : place N w (i.val-w) = i :=
      Subtype.ext ((h₀ _ hv).trans (by abel))
    simpa only [Function.comp_apply,he] using hf _ hv
  have h₁ := region_mono z (by omega : 3*t ≤ R)
  have h₂ (i : Site) (hi : i ∈ region z (3*t)) : cube (w+z) (3*t) (place N w i) := by
    rw [cube,h₀ _ (h₁ hi),add_sub_add_left_eq_sub]
    exact mem_region.mp hi
  have he := Interior.residual (in_band β.property) hc _ _ (h₂ x hx) (h₂ y hy) ht
  rw [h₀ _ (h₁ hx),h₀ _ (h₁ hy),add_sub_add_left_eq_sub] at he
  exact he.trans (add_le_add (Weak.Lower.contracted _ π u _ _) le_rfl)

theorem Comparison.erased [DecidableEq I] {r : Option I → ℝ} {h : ℝ}
    (S : Finset I) (hh : 0 ≤ h) (hr : r none = 0)
    (hc : Comparison g (r ∘ some) P β Z) :
    Comparison (ghost g S hh) r (some ∘ P) β Z := by
  intro z R t ht hz u hu hu' hf x hx y hy
  have he : u none = 0 := le_antisymm ((hu' none).trans_eq hr) (hu none)
  simp only [Function.comp_apply,Jump.erase_response g S hh he]
  exact hc z R t ht hz (u ∘ some) (fun _ => hu _) (fun _ => hu' _) hf _ hx _ hy


open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Region (position)
open Critical.Cut (box_subset)

theorem Comparison.periodic {P : Side} {r : Cube P → ℝ}
    (o : Cube P) (hp : 2*N < P.val) (hq : r ≤ 1) :
    Comparison (Region.graph P) r (Region.place o)
      ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩ (box N) := by
  intro z R t ht hz u hu hu' hf x hx y hy
  have hs : 2*R < P.val := by
    have hv := Finset.card_le_card hz
    rw [region,Finset.card_image_of_injective _ (add_right_injective _),box_card,box_card] at hv
    by_contra! h
    exact (not_lt_of_ge hv) (Nat.pow_lt_pow_left (by omega) (by decide))
  have hc : Fresh (ball R (Region.place o z)) u := by
    refine ⟨hu,hu'.trans hq,?_⟩
    intro i hi
    have hx' := hf _ (mem_region.mpr (show position (Region.place o z) i + z - z ∈ box R by
      rw [add_sub_cancel_right]
      exact Region.mem_iff.mp hi))
    rwa [Region.place_add,Region.place_position] at hx'
  let X : ↥(box R) := ⟨x-z,box_subset (by omega) (mem_region.mp hx)⟩
  let Y : ↥(box R) := ⟨y-z,box_subset (by omega) (mem_region.mp hy)⟩
  have he := Region.embed hs hc X Y
  change response _ _ _ _ ≤ response _ _ (Region.place _ (x-z)) (Region.place _ (y-z)) at he
  rw [← Region.place_add,← Region.place_add,sub_add_cancel,sub_add_cancel] at he
  have hd : Linear.Clear (N := R) 1 0 R :=
    ⟨zero_le_one,le_rfl,fun _ hi => by simpa only [zero_add] using hi,fun _ _ => rfl⟩
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hl := Interior.residual (s := t) hβ hd X Y
    (by rw [cube,sub_zero]; exact mem_region.mp hx)
    (by rw [cube,sub_zero]; exact mem_region.mp hy) ht
  dsimp only [X,Y] at hl
  rw [sub_sub_sub_cancel_right] at hl
  exact hl.trans (add_le_add he le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
