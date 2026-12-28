module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Probe

/-! # Translation averages preserve flat regions, bounds, and lattice curls -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

variable {f : Site → ℝ} {y : Site} {c K : ℝ}

theorem triple_eq (hr : 3*r ≤ m) (hf : ∀ z ∈ box m, f (y+z) = c) :
    triple r f y = c := by
  refine blur_eq fun u hu => blur_eq fun v hv => blur_eq fun w hw => ?_
  rw [add_assoc,add_assoc]
  exact hf _ (box_le (by omega : r+(r+r) ≤ m)
    (Construction.Displacement.add_mem hu (Construction.Displacement.add_mem hv hw)))

theorem blur_le (hf : ∀ z ∈ box r, |c - f (y+z)| ≤ K) : |c - blur r f y| ≤ K := by
  have he := Source.Local.blur_sub r (fun _ => c) f
  rw [Source.Local.blur_const] at he
  change |(fun y => c - blur r f y) y| ≤ K
  rw [← he,blur,abs_mul,abs_of_pos (inv_pos.mpr (Source.Local.card_pos r))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hf)) (inv_pos.mpr (Source.Local.card_pos r)).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (Source.Local.card_pos r).ne']

theorem triple_le (hr : 3*r ≤ m) (hf : ∀ z ∈ box m, |c - f (y+z)| ≤ K) :
    |c - triple r f y| ≤ K := by
  refine blur_le fun u hu => blur_le fun v hv => blur_le fun w hw => ?_
  rw [add_assoc,add_assoc]
  exact hf _ (box_le (by omega : r+(r+r) ≤ m)
    (Construction.Displacement.add_mem hu (Construction.Displacement.add_mem hv hw)))

theorem triple_sum (r : ℕ) (F : Fin n → Site → ℝ) :
    triple r (fun y => ∑ i, F i y) = fun y => ∑ i, triple r (F i) y := by
  unfold triple
  rw [blur_sum r _ F,blur_sum r _ (fun i => blur r (F i)),
    blur_sum r _ (fun i => blur r (blur r (F i)))]

theorem blur_curl (r : ℕ) (A : Difference.Tensor) (i : Fin 3) :
    blur r (curl A i) = curl (fun j k => blur r (A j k)) i := by
  unfold curl
  rw [blur_sum r _ (fun j y => delta j (A i j) y - delta j (A j i) y)]
  simp only [blur_delta,blur_sub]

theorem triple_curl (r : ℕ) (A : Difference.Tensor) (i : Fin 3) :
    triple r (curl A i) = curl (fun j k => triple r (A j k)) i := by
  unfold triple
  rw [blur_curl,blur_curl,blur_curl]

theorem wordField_eq (a : Spacing) (h : ℝ) (r : ℕ) (x : Fin n → Site)
    (i : Fin 3) (y : Site) :
    wordField a h r x i y =
      ∑ k, curl (fun j l => triple r (potential a (wordRadius a h) (x k) j l)) i y := by
  change triple r (fun z => ∑ k, curl (potential a (wordRadius a h) (x k)) i z) y = _
  rw [triple_sum r (fun k => curl (potential a (wordRadius a h) (x k)) i)]
  simp only [triple_curl]

theorem pairField_eq (a : Spacing) (h : ℝ) (r : ℕ) (x : Fin 2 → Site) :
    pairField a h r x = curl (fun i j => triple r (jointPotential a h x i j)) := by
  funext i
  rw [pairField,pairField_curl,triple_curl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
