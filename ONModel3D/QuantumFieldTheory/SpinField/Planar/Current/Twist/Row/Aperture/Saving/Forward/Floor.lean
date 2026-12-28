module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Loss

/-! A fixed enlargement contains both roots, all endpoints and
the shifted inner site. The full-clock lower bound is independent
of the displacement subsequently chosen inside this patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {d : ℝ}

def patch (V : Contact.Annulus) (j : ℕ) := box ((V.C+3)*2^j)

structure Floor (V : Contact.Annulus) (j N : ℕ) (d : ℝ) : Prop where
  inside : patch V j ⊆ box N
  response : ∀ a b : Cell N, a.val ∈ patch V j → b.val ∈ patch V j →
    2 * (d * axial ν (2^j)) ≤ Bridge.response (G N) 1 a b

theorem patch_center (hx : x.val ∈ Contact.region V j) : x.val ∈ patch V j :=
  Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega : V.C+2 ≤ V.C+3)) hx

theorem patch_shift (hx : x.val ∈ Contact.region V j) {z : Site}
    (hz : dist z x.val ≤ (2:ℝ)^j) : z ∈ patch V j :=
  Contact.around_box (C := V.C+2) hx
    (Contact.around_mem.mpr (by rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_two]; exact hz)) le_rfl

theorem patch_box (V : Contact.Annulus) (hb : b.val ∈ box (2^j)) : b.val ∈ patch V j :=
  Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (by omega : 0 < V.C+3)) hb

theorem Floor.lower (h : Floor V j N d) (hd : 0 < d)
    (ha : a.val ∈ patch V j) (hb : b.val ∈ patch V j) :
    d * axial ν (2^j) ≤ kernel (G N) 1 (XY.evaluation a / XY.evaluation b) := by
  rw [kernel,Graph.weaken_one,← response_one]
  exact (le_mul_of_one_le_left (mul_pos hd (axial_pos free_at_chi _)).le one_le_two).trans
    (h.response a b ha hb)

theorem floor (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (V : Contact.Annulus) : ∃ d > (0:ℝ), ∀ j, ∀ᶠ N in atTop, Floor V j N d := by
  obtain ⟨K,hK⟩ := Prediction.shrink free_at_chi
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (6*(V.C+3)) (show (1:ℕ) < 2 by decide)
  obtain ⟨D,hD,he⟩ := Window.shift hp hA hg l
  have hD' := zero_lt_one.trans_le hD
  refine ⟨1/(4*D),by positivity,fun j => ?_⟩
  let r := (V.C+3)*2^j
  have hr : 0 < r := by unfold r; positivity
  have hsmall : 6*r ≤ 2^(j+l) := by
    rw [pow_add,mul_comm (2^j),show 6*r = 6*(V.C+3)*2^j from (mul_assoc ..).symm]
    exact Nat.mul_le_mul_right _ hl.le
  have he' := (he j).trans (mul_le_mul_of_nonneg_left
    (Threshold.axial_antitone free_at_chi hsmall) hD'.le)
  filter_upwards [StatisticalMechanics.eventually_subset_box (patch V j),
    StatisticalMechanics.eventually_subset_box (Prediction.region 0 (K*r))] with N hv hw
  refine ⟨hv,fun a b ha hb => ?_⟩
  have ha' : a.val-0 ∈ box r := by rw [sub_zero]; exact ha
  have hb' : b.val-0 ∈ box r := by rw [sub_zero]; exact hb
  refine le_trans ?_ (hK.residual free_at_chi hr hw (q := 1) zero_le_one
    (fun _ _ => rfl) ha' hb')
  refine le_trans ?_ (div_le_div_of_nonneg_right (Prediction.inner_lower free_at_chi ha' hb') zero_le_two)
  field_simp
  linarith only [he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
