module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true two-point denominator is unchanged when translating
the second endpoint. Keep all pairings on the same free lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)
open Rigid.Special.WallFilter

variable {F : Frame} {X Y : Observable} {u L : ℝ} {w : Site}

theorem traceRatio_shift (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : IsBoundedObservable X) (w z : Site) :
    F.traceRatio w (shift (w+z) X) = F.traceRatio (-w) (shift z X) := by
  let G : Frame := { F with A := X }
  exact traceTerm_shift (F := G) hν hx w z

theorem traceRatio_smul (F : Frame) (w : Site) (b : ℝ) (X : Observable) :
    F.traceRatio w (b • X) = b * F.traceRatio w X := by
  simp only [traceRatio,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,integral_const_mul,mul_div_assoc]

theorem traceRatio_difference (F : Frame) (w : Site) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) :
    F.traceRatio w (X-Y) = F.traceRatio w X - F.traceRatio w Y := by
  have hw := traceWord_bound w
  simp only [traceRatio,Pi.mul_apply,Pi.sub_apply,sub_mul]
  rw [integral_sub ((hx.mul hw).integrable F.ν) ((hy.mul hw).integrable F.ν),sub_div]

theorem traceRatio_sum {ι : Type} (F : Frame) (w : Site) (s : Finset ι)
    {f : ι → Observable} (h : ∀ i, IsBoundedObservable (f i)) :
    F.traceRatio w (∑ i ∈ s, f i) = ∑ i ∈ s, F.traceRatio w (f i) := by
  simp only [traceRatio,Pi.mul_apply,Finset.sum_apply,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((h i).mul (traceWord_bound w)).integrable F.ν),
    Finset.sum_div]

theorem traceRatio_pair (F : Frame) (w : Site) (m : ℕ) (g : Site → ℝ)
    (hx : IsBoundedObservable X) :
    F.traceRatio w (Lattice.pair m g X) = ∑ z ∈ box m, g z * F.traceRatio w (shift z X) := by
  rw [Lattice.pair,traceRatio_sum (f := fun z => g z • shift z X) _ _ _ (fun z => (hx.translate z).smul (g z))]
  simp only [traceRatio_smul]

private theorem translated_clip (hu : 0 < u) (hR : 1 ≤ u*exp F.t)
    (hL : ‖F.position w‖ + 4*u ≤ L) (g : Site → ℝ) :
    (∑ z ∈ box (F.extent L), F.clip u (z-w) * g z) =
      ∑ z ∈ box (F.extent u), F.clip u z * g (w+z) := by
  have hs : (box (F.extent u)).image (w + ·) ⊆ box (F.extent L) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [Critical.mem_box_norm] at hy ⊢
    refine (norm_add_le w y).trans (le_trans ?_ (Nat.le_ceil _))
    rw [position_norm] at hL
    have ht := mul_le_mul_of_nonneg_right hL (exp_pos F.t).le
    rw [add_mul,div_mul_cancel₀ _ (exp_pos _).ne'] at ht
    have hi : (F.extent u : ℝ) < 8*(u*exp F.t)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [ht,hR,hi,hy,norm_nonneg w]
  rw [← Finset.sum_subset hs (fun z _ hz => ?_),Finset.sum_image
    (fun _ _ _ _ h => add_left_cancel h)]
  · simp only [add_sub_cancel_left]
  have hn : z-w ∉ box (F.extent u) := fun h =>
    hz (Finset.mem_image.mpr ⟨z-w,h,add_sub_cancel ..⟩)
  rw [(F.clip_cut hu).support _ hn,zero_mul]

theorem traceWeight_sum (hu : 0 < u) (hR : 1 ≤ u*exp F.t)
    (hL : ‖F.position w‖ + 4*u ≤ L) (g : Site → ℝ) :
    (∑ z ∈ box (F.extent L), F.traceWeight L u w z * g z) =
      (∑ z ∈ box (F.extent L), F.clip L z * g z) -
      (∑ z ∈ box (F.extent u), F.clip u z * g z) -
      ∑ z ∈ box (F.extent u), F.clip u z * g (w+z) := by
  have h₀ : ‖F.position 0‖ + 4*u ≤ L := by
    rw [position_zero,norm_zero]
    linarith only [hL,norm_nonneg (F.position w)]
  have h := translated_clip hu hR h₀ g
  simp only [sub_zero,zero_add] at h
  simp only [traceWeight_split hu hL,sub_mul,Finset.sum_sub_distrib,h,translated_clip hu hR hL]

theorem traceSum_eq (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 1 ≤ u*exp F.t) (hL : ‖F.position w‖ + 4*u ≤ L)
    (ha : IsBoundedObservable F.A) :
    F.traceSum L u w = F.traceRatio w (Lattice.pair (F.extent L) (F.clip L) F.A) -
      F.traceRatio w (Lattice.pair (F.extent u) (F.clip u) F.A) -
      F.traceRatio (-w) (Lattice.pair (F.extent u) (F.clip u) F.A) := by
  rw [traceSum,traceWeight_sum hu hR hL]
  simp only [traceRatio_pair _ _ _ _ ha,traceTerm_shift hν ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
