module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First

/-!
# Two-scale recursion for the second moment of a current array
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


def FirstAt (L : ℝ) (r : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ a : Site → ℝ, (∀ x, |a x| ≤ 1) →
    prediction (array r i a) (3*r) ≤ L*r

def SquareAt (V : ℝ) (r : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ a : Site → ℝ, (∀ x, |a x| ≤ 1) →
    normMoment (3*r) 2 (wall (3*r) (array r i a)) ≤ V*(r:ℝ)^2

variable {L U V D δ : ℝ} {M : ℕ}

theorem first_at (ht : Current.BoundedTwist) (hb : BoundedPrediction) :
    ∃ b : ℕ, 2 ≤ b ∧ ∃ L : ℝ, 0 < L ∧ ∀ r, b ≤ r → FirstAt L r := by
  obtain ⟨n,C,A,hc⟩ := costs ht
  obtain ⟨B,hB,hb⟩ := hb
  have hC := hc.pos
  exact ⟨n, hc.lower, 27*C*B, by positivity, fun r hr i _ ha => first hc (hb r) hB hr i ha⟩

theorem piece_first (hL : FirstAt L s) (hs : 0 < s) (r : ℕ) (i : Fin 3)
    (ha : ∀ x, |a x| ≤ 1) (x : Site) :
    (∫ σ, |piece r s i a x σ| ∂(freeCube (3*s)).toMeasure) ≤ L*s := by
  have h := hL i _ (cellWeight_le ha r x)
  rw [prediction_wall (array_local hs _ _).bounded.1] at h
  exact h

theorem piece_remote (hu : Remote U δ M) (hU : 0 < U) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hsq : SquareAt V s) (hs : 2 ≤ s) (hr : M*s ≤ r)
    (hx : x ∈ box (2*r)) (i : Fin 3) (ha : ∀ x, |a x| ≤ 1)
    (hH : Continuous H) (hl : DependsOn H (cubeWall (3*r) : Set Site))
    (hn : ∀ σ, 0 ≤ H σ) (hp : ∀ σ, H σ ≤ 1)
    (he : (∫ σ, H σ ∂(freeCube (3*r)).toMeasure) ≤ δ*s/r) :
    (∫ σ, |push x (piece r s i a x) σ|^2 * H σ ∂(freeCube (3*r)).toMeasure) ≤
      U * (V*(s:ℝ)^2 * (2*(δ*s/r))) := by
  refine (hu r s hs hr x hx _ (piece_local (by omega) r i a x) H hH hl hn hp).trans ?_
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hsq i _ (cellWeight_le ha r x))
    (add_le_add he le_rfl) (add_nonneg (integral_nonneg hn) (by positivity)) (by positivity)) hU.le

theorem piece_sum (hc : Costs n C A) (hu : Remote U δ M) (hU : 0 < U) (hV : 0 ≤ V)
    (hL : 0 < L) (hδ : 0 < δ) (hsq : SquareAt V s) (hfirst : FirstAt L s)
    (hs : 2 ≤ s) (hn : n ≤ s) (hr : M*s ≤ r) (hr' : 3*s ≤ r)
    (i : Fin 3) (ha : ∀ x, |a x| ≤ 1) (hH : Continuous H)
    (hl : DependsOn H (cubeWall (3*r) : Set Site))
    (hp : ∀ σ, 0 ≤ H σ) (ht : ∀ σ, H σ ≤ 1)
    (he : (∫ σ, H σ ∂(freeCube (3*r)).toMeasure) ≤ δ*s/r) :
    (∫ σ, (aggregate r (piece r s i a) σ)^2 * H σ ∂(freeCube (3*r)).toMeasure) ≤
      ((box (2*r)).card:ℝ) *
        (((box (48*s)).card:ℝ) * (U * (V*(s:ℝ)^2 * (2*(δ*s/r)))) +
        ((box (2*r)).card:ℝ) * (C^2 * (L*s * (L*s)))) := by
  have hf := piece_local (by omega : 0 < s) r i a
  have hh : IsBoundedObservable H := .of_continuous hH
  have hb (x : Site) : IsBoundedObservable (push x (piece r s i a x)) :=
    (hf x).bounded.translate _
  have hg (x : Site) (hx : x ∈ box (2*r)) :=
    piece_remote hu hU hV hδ hsq hs hr hx i ha hH hl hp ht he
  refine sum_pairs (fun x => (hf x).bounded) hh (by positivity) (by positivity)
    (fun x hx y hy => weightedPair_near (hb x) (hb y) hh hp (hg x hx) (hg y hy)) ?_
  intro x hx y hy hd
  refine (weightedPair_far (hb x) (hb y) hh hp ht (3*r)).trans ?_
  refine (hc.two (by omega : n ≤ 3*s) (by omega : 2*(3*s) ≤ 3*r)
    (Cut.box_subset (by omega) hx) (Cut.box_subset (by omega) hy) hd (hf x) (hf y)).trans ?_
  have hw := piece_first hfirst (by omega) r i ha
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hw x) (hw y)
    (integral_nonneg fun _ => abs_nonneg _) (by positivity)) (sq_nonneg _)

theorem test_estimate (hr : 0 < r) (hf : FirstAt L r) (i : Fin 3)
    (ha : ∀ x, |a x| ≤ 1) (hD : 0 < D)
    (h : L * r ≤ D * δ * s) :
    (∫ σ, test (D*r) (wall (3*r) (array r i a)) σ ∂(freeCube (3*r)).toMeasure) ≤ δ*s/r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hx := (array_local hr i a).bounded
  have hl := hf i a ha
  rw [prediction_wall hx.1] at hl
  refine (test_integral (update_continuous (array_continuous r i a) (box (3*r-1))) (freeCube (3*r)) (D*r)).trans ?_
  refine (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ D*(r:ℝ))).trans ?_
  rw [div_le_div_iff₀ (by positivity) hp]
  exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology


def cost (C L q : ℝ) : ℝ := 256^2 * (C*L)^2 * q^4

theorem normalize {p t u r s V U δ C L q : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hv : 0 ≤ V) (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (hpt : p ≤ 256*r^3) (hut : u ≤ 4000000*s^3)
    (ht : s^3 ≤ t) (hm : r ≤ q*s)
    (hsmall : 2*256*4000000*U*δ ≤ 1/2) :
    p * (u * (U * (V*s^2 * (2*(δ*s/r)))) + p * (C^2 * (L*s * (L*s)))) ≤
      t^2 * ((V/2 + cost C L q)*r^2) := by
  rw [mul_add, add_mul, mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (256*r^3) * ((4000000*s^3) * (U * (V*s^2 * (2*(δ*s/r))))) :=
        mul_le_mul hpt (mul_le_mul_of_nonneg_right hut (by positivity)) (by positivity)
          (by positivity)
      _ = (s^3)^2 * ((2*256*4000000*U*δ)*V*r^2) := by field_simp
      _ ≤ t^2 * (1/2 * V*r^2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hv) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  · have hsq : 0 ≤ C^2 * (L*s * (L*s)) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    calc
      _ ≤ (256*r^3) * ((256*r^3) * (C^2 * (L*s * (L*s)))) :=
        mul_le_mul hpt (mul_le_mul_of_nonneg_right hpt hsq) (mul_nonneg hp hsq) (by positivity)
      _ = r^4 * (256^2 * (C*L)^2 * s^2 * r^2) := by ring
      _ ≤ (q*s)^4 * (256^2 * (C*L)^2 * s^2 * r^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hm 4) (by positivity)
      _ = (s^3)^2 * (cost C L q * r^2) := by unfold cost; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
        (by unfold cost; positivity)

theorem cardinal {s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    ((box (2*r)).card:ℝ) ≤ 256*(r:ℝ)^3 ∧
      ((box (48*s)).card:ℝ) ≤ 4000000*(s:ℝ)^3 := by
  have hu := card_le (by positivity : 0 < 2*r)
  have hv := card_le (by positivity : 0 < 48*s)
  push_cast at hu hv
  constructor
  · linarith only [hu, pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
  · linarith only [hv, pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 3]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


variable {L U V D δ q : ℝ} {M : ℕ}

theorem upgrade (hc : Costs n C A) (hu : Remote U δ M) (hU : 0 < U)
    (hV : 0 < V) (hL : 0 < L) (hδ : 0 < δ) (hD : 0 < D)
    (hsmall : 2*256*4000000*U*δ ≤ 1/2)
    (hd : L*q ≤ D*δ) (hv : D^2 + cost C L q ≤ V / 2)
    (hsq : SquareAt V s) (hf : FirstAt L s) (hg : FirstAt L r)
    (hs : 2 ≤ s) (hn : n ≤ s) (hr : M*s ≤ r) (hr' : 3*s ≤ r)
    (hm : (r:ℝ) ≤ q*s) : SquareAt V r := by
  have hs' : 0 < s := by omega
  have hr₀ : 0 < r := by omega
  intro i a ha
  let Y := wall (3*r) (array r i a)
  have he : L*r ≤ D*δ*s := calc
    _ ≤ L*(q*s) := mul_le_mul_of_nonneg_left hm hL.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity)
  have htest := test_estimate hr₀ hg i ha hD he
  have hx := array_local hr₀ i a
  have hY : Continuous Y := update_continuous (array_continuous _ _ _) _
  have ht := wall_dependsOn (by positivity) hx.bounded.1 hx.depends
  have hl : DependsOn (test (D*r) Y) (cubeWall (3*r) : Set Site) :=
    fun _ _ h => congrArg (fun u : ℝ => min 1 (|u| / (D*r))) (ht h)
  have hx' := piece_sum hc hu hU hV.le hL hδ hsq hf hs hn hr hr' i ha
    (test_continuous hY _) hl (test_nonneg (by positivity) Y) (test_le _ _) htest
  have hcard := cardinal hs' hr₀
  have hnorm := normalize (Nat.cast_pos.mpr hs') (Nat.cast_pos.mpr hr₀)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV.le hU.le hδ.le
    hcard.1 hcard.2 (card_ge s) hm hsmall (C := C) (L := L)
  have hpow : 0 < ((box s).card:ℝ)^2 := by
    have hi := lt_of_lt_of_le (by positivity : 0 < (s:ℝ)^3) (card_ge s)
    exact pow_pos hi _
  have hw := (tail_refine hs' hr' i a (by positivity : 0 < D*r)).trans (hx'.trans hnorm)
  have hw' := le_of_mul_le_mul_left hw hpow
  rw [mul_pow D] at hw'
  exact (sub_le_iff_le_add.mp hw').trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hv]) (sq_nonneg _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
