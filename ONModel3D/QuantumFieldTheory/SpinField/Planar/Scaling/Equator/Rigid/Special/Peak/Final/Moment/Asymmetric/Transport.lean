module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the common exponent and starting radius independently of both
the wall charges and the far-band coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

theorem passage (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p ∈ Ioc (1:ℝ) (9/8), ∃ K ≥ (1:ℝ), ∃ W ≥ (1:ℝ), Passage ν p K W := by
  obtain ⟨p,hp,A,hA,i,j,hi,hg⟩ := Center.remote hν
  obtain ⟨D,n,hd⟩ := Shield.packing ν
  obtain ⟨U,hu⟩ := Price.rate
  let C := 20000*(i:ℝ)
  have hc : 1 ≤ C := by unfold C; linarith only [show (1:ℝ) ≤ i by exact_mod_cast hi]
  let K := max 1 (max (A*20000^p) (Outer.factor U D C + Center.total*(A*20000^p*D)))
  let W := max (max C (10^8)) (max (j:ℝ) ((n:ℝ)*10^5))
  have h₁ : C ≤ W := le_max_of_le_left (le_max_left ..)
  have h₂ : 10^8 ≤ W := le_max_of_le_left (le_max_right ..)
  have h₃ : (j:ℝ) ≤ W := le_max_of_le_right (le_max_left ..)
  have h₄ : (n:ℝ)*10^5 ≤ W := le_max_of_le_right (le_max_right ..)
  have hs {F : Frame} {R : ℝ} (hρ : F.ρ ∈ Ioc (0:ℝ) (1/10^10))
      (ht : W ≤ exp F.t) (hr : W ≤ R) : Center.Scale F R C i j :=
    ⟨le_trans (by norm_num) (h₂.trans ht),le_trans (by norm_num) (h₂.trans hr),
      hρ,le_rfl,hc,h₃.trans ht⟩
  refine ⟨p,hp,K,le_max_left ..,W,hc.trans h₁,?_,?_⟩
  · intro F hF hρ ht z R hr f X Y B M J L P H h
    subst ν
    have hn : n ≤ Center.pin F := by
      have h' : (n:ℝ) ≤ exp F.t / 10^5 := by linarith only [h₄.trans ht]
      exact Nat.cast_le (α := ℝ) |>.mp (h'.trans (Nat.le_ceil _))
    have hS := hs hρ ht hr
    have b : Center.Chain F (field F R z f) X Y z B M J L P p A D R C i j n :=
      ⟨h.toWindow.center hν hS.length hρ,h.distant,hν,hg,hd,hp,hA,rfl,hS,hn⟩
    have hv := h.inside b (h₁.trans hr)
    have ht' := h.compare ⟨hρ,hS.length,h₂.trans hr,rfl⟩ hu hd hn hν hc (h₁.trans hr)
    have hh := rpow_le_rpow_of_exponent_le (hc.trans (h₁.trans hr))
      (show (-5/4:ℝ) ≤ -p by linarith only [hp.2])
    have hM := b.center.nonneg
    have hJ := zero_lt_one.trans_le h.large
    have hP := (prediction_nonneg ..).trans h.price
    have hH := h.nonneg
    have hR := zero_lt_one.trans_le (hc.trans (h₁.trans hr))
    have ha := Outer.factor_pos hu.pos hd.pos (zero_lt_one.trans_le hc)
    have ht'' := ht'.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have hK : Outer.factor U D C + Center.total*(A*20000^p*D) ≤ K :=
      le_max_of_le_right (le_max_right ..)
    refine (abs_sub_le _ (signal F (field F R z f) X Y z (R/C)) _).trans
      ((add_le_add ht'' hv).trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK hM) hJ.le) hH) hP) (by positivity))
  intro F hF hρ ht z R hr Y P hy X hx hd
  subst ν
  exact transmit hg (zero_lt_one.trans hp.1) hA (hs hρ ht hr) rfl (h₁.trans hr)
    (le_max_of_le_right (le_max_left ..)) hy hx hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
