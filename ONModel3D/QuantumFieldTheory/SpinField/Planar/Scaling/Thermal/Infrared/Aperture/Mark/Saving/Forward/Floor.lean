module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Magnetic

/-! A fixed enlargement contains both roots, all endpoints and
the shifted inner site. The full-clock lower bound is independent
of the displacement subsequently chosen inside this patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward

open Current.Twist.Row.Aperture.Saving (Cell ball Kept)
open Thermal.Length
open Current.Twist.Row.Aperture.Saving.Forward (kernel)
open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open scoped ENNReal Classical

variable {τ : Length.Band}
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {d : ℝ}

def patch (V : Contact.Annulus) (j : ℕ) := box ((V.C+3)*2^j)

structure Floor (τ : Length.Band) (V : Contact.Annulus) (j N : ℕ) (d : ℝ) : Prop where
  inside : patch V j ⊆ box N
  response : ∀ a b : Cell N, a.val ∈ patch V j → b.val ∈ patch V j →
    2 * (d * axial (XY.freeState τ) (2^j)) ≤ Bridge.response (Clock.graph τ N) 1 a b

theorem patch_center (hx : x.val ∈ Contact.region V j) : x.val ∈ patch V j :=
  Critical.Cut.box_subset (Nat.mul_le_mul_right _ (by omega : V.C+2 ≤ V.C+3)) hx

theorem patch_shift (hx : x.val ∈ Contact.region V j) {z : Site}
    (hz : dist z x.val ≤ (2:ℝ)^j) : z ∈ patch V j :=
  Contact.around_box (C := V.C+2) hx
    (Contact.around_mem.mpr (by rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_two]; exact hz)) le_rfl

theorem patch_box (V : Contact.Annulus) (hb : b.val ∈ box (2^j)) : b.val ∈ patch V j :=
  Critical.Cut.box_subset (Nat.le_mul_of_pos_left _ (by omega : 0 < V.C+3)) hb

theorem Floor.lower (h : Floor τ V j N d) (hd : 0 < d)
    (ha : a.val ∈ patch V j) (hb : b.val ∈ patch V j) :
    d * axial ν (2^j) ≤ kernel (G N) 1 (XY.evaluation a / XY.evaluation b) := by
  rw [kernel,Graph.weaken_one,← response_one]
  exact (le_mul_of_one_le_left (mul_pos hd ((Return.Active.band τ).axial_pos _)).le one_le_two).trans
    (h.response a b ha hb)

theorem floor (hb : Bounds) (V : Contact.Annulus) :
    ∃ d > (0:ℝ), ∀ (τ : Length.Band) (j : ℕ), (2:ℝ)^j * m τ ≤ 1 →
      ∀ᶠ N in atTop, Floor τ V j N d := by
  obtain ⟨K,hK,hu⟩ := Interior.enlargement
  obtain ⟨B,hB,hmag⟩ := hb.density.magnetic_lower hb.hc (2*(V.C+3))
  have hd := zero_lt_one.trans_le hb.hD
  refine ⟨1/(4*hb.D*B),by positivity,fun τ j hm => ?_⟩
  let r := (V.C+3)*2^j
  have hr : 0 < r := by unfold r; positivity
  have hτ := in_band τ.property
  have hν := Return.Active.band τ
  filter_upwards [StatisticalMechanics.eventually_subset_box (patch V j),
    StatisticalMechanics.eventually_subset_box (box (K*r))] with N hv hw
  refine ⟨hv,fun a b ha hb' => ?_⟩
  have hba : b.val-a.val ∈ box (2*r) := by
    have h₁ := Critical.mem_box_norm.mp (show a.val ∈ box r from ha)
    have h₂ := Critical.mem_box_norm.mp (show b.val ∈ box r from hb')
    rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two]
    exact (norm_sub_le ..).trans (by linarith only [h₁,h₂])
  have ht := hmag τ j hm (b.val-a.val) (by rwa [Nat.mul_assoc])
  have he := ((hb.record τ j hm).decay j).trans
    (mul_le_mul_of_nonneg_left ht hd.le)
  have hclear : Length.Linear.Clear (fun _ : Cell N => (1:ℝ)) 0 (K*r) :=
    ⟨zero_le_one,le_rfl,fun x hx => by simpa only [zero_add] using hw hx,fun _ _ => rfl⟩
  have h₃ : 6*r ≤ K*r := Nat.mul_le_mul_right _ hK
  have hx (x : Cell N) (hh : x.val ∈ patch V j) : Arrival.cube 0 (3*r) x := by
    rw [Arrival.cube, sub_zero]
    exact Critical.Cut.box_subset (by omega : r ≤ 3*r) hh
  have heq := Interior.residual hτ hclear a b (hx a ha) (hx b hb') h₃
  have hdrop := hu K le_rfl τ hτ r hr
  have hl : Critical.Drop.axial (XY.freeState τ) (9*r) ≤
      spinTwoPoint (XY.freeState τ) (b.val-a.val) := hν.magnetic_order.axis_le (show (∑ i, ((b.val-a.val) i).natAbs) ≤ 9*r from
    (NonGaussian.Charge.Cube.l1_le hba).trans (by omega))
  have ht' : twoPoint (XY.freeState τ) (b.val-a.val) ≤
      2 * response (Clock.graph τ N) 1 a b := by
    change spinTwoPoint (XY.freeState τ) (b.val-a.val) ≤
      2 * response (freeGraph hτ.1.le (box N)) (fun _ => 1) a b
    linarith only [heq,hdrop,hl]
  have hunit := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht' hB.le) hd.le)
  field_simp
  linarith only [hunit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
end
