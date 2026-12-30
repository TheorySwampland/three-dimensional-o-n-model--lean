module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Ordinary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The finite-field estimate is given in lattice coordinates.
A Euclidean separation of twice the required width suffices in the
physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time.Light.Plane (samplePoint)
open Equator.Plane (layer place)
open Condition.Quantum (record state)

def Screen (a : ℝ) {n : ℕ} (f : ↥(box n) → ℝ) (K b ε : ℝ) : Prop :=
  ∀ Z P Q, Z ⊆ layer n → P ⊆ layer n \ Z → Q ⊆ layer n \ Z →
    (∀ i ∈ P, a * ‖place i‖ ≤ K) →
    (∀ i ∈ P, ∀ j ∈ Q, b ≤ a * dist (place i) (place j)) → Partition.info (record f) Z P Q ≤ ε

structure Gap (K b : ℝ) (A B : Set ℂ) : Prop where
  near : ∀ z ∈ A, ‖z‖ ≤ K
  far : ∀ z ∈ A, ∀ w ∈ B, 2*b ≤ dist z w

variable {t : ℕ → ℝ} {i n : ℕ} {f : ↥(box n) → ℝ} {K b ε : ℝ}
    {Z P Q : Finset Sweep.Site} {A B : Set ℂ}

theorem place_le (x : Sweep.Site) : ‖place x‖ ≤ ‖Sweep.embed x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  fin_cases j
  · simp [place]
  · simpa [place,Int.norm_eq_abs] using Complex.abs_re_le_norm (Sweep.embed x)
  simpa [place,Int.norm_eq_abs] using Complex.abs_im_le_norm (Sweep.embed x)

theorem embed_le (x : Sweep.Site) : ‖Sweep.embed x‖ ≤ 2 * ‖place x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  exact add_le_add (by simpa [place,Int.norm_eq_abs] using norm_le_pi_norm (place x) 1)
    (by simpa [place,Int.norm_eq_abs] using norm_le_pi_norm (place x) 2)

theorem dist_sample (t : ℕ → ℝ) (i : ℕ) (x y : Sweep.Site) :
    dist (samplePoint t i x) (samplePoint t i y) ≤ 2 * (Real.exp (-t i) * dist (place x) (place y)) := by
  have he : place (x-y) = place x - place y := by
    ext j
    fin_cases j <;> simp [place]
  rw [samplePoint,samplePoint,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,← map_sub,dist_eq_norm,← he,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (embed_le _) (Real.exp_pos _).le

theorem Screen.apply (h : Screen (Real.exp (-t i)) f K b ε) (hg : Gap K b A B)
    (hz : Z ⊆ layer n) (hp : P ⊆ layer n \ Z) (hq : Q ⊆ layer n \ Z)
    (ha : ∀ x ∈ P, samplePoint t i x ∈ A) (hb : ∀ x ∈ Q, samplePoint t i x ∈ B) :
    Partition.info (record f) Z P Q ≤ ε := by
  refine h _ _ _ hz hp hq (fun x hx => ?_) fun x hx y hy => ?_
  · have hh := hg.near _ (ha x hx)
    rw [samplePoint,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    exact (mul_le_mul_of_nonneg_left (place_le x) (Real.exp_pos _).le).trans hh
  have hd := (hg.far _ (ha x hx) _ (hb y hy)).trans (dist_sample t i x y)
  exact le_of_mul_le_mul_left hd zero_lt_two

open Filter MeasureTheory Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra

theorem Screen.zone (h : Screen (Real.exp (-t i)) f K b ε) (hg : Gap K b A B) :
    Partition.info (record f) ∅ (Strong.zone t A i n) (Strong.zone t B i n) ≤ ε := by
  refine h.apply hg (Finset.empty_subset _) ?_ ?_
    (fun _ hx => (mem_zone.mp hx).2) (fun _ hx => (mem_zone.mp hx).2)
  · rw [Finset.sdiff_empty]
    exact fun _ hx => (mem_zone.mp hx).1
  rw [Finset.sdiff_empty]
  exact fun _ hx => (mem_zone.mp hx).1

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M N : VonNeumannAlgebra H}
    {F : ℕ → ∀ n : ℕ, ↥(box n) → ℝ}

theorem Gap.disjoint (h : Gap K b A B) (hb : 0 < b) : Disjoint A B := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hd := h.far z hz z hz'
  rw [dist_self] at hd
  exact hd.not_gt (mul_pos zero_lt_two hb)

theorem Gap.ordinary (h : Gap K b A B) (hb : 0 < b) (hV : (V : Filter Index) ≤ mesh U)
    (ha : Local J M (sampled (zone t A))) (hc : Local J N (sampled (zone t B)))
    (hΩ : ‖Ω‖ = 1) (he : Ultra.vector V (state F) = J Ω) (hm : Apart M N)
    (hk : ∀ᶠ i in U, ∀ᶠ n in atTop, Screen (Real.exp (-t i)) (F i n) K b ε) :
    Ordinary Ω M N ε := by
  refine ha.ordinary hV hc hΩ he hm (fun _ _ _ hy => (mem_zone.mp hy).1)
    (fun _ _ _ hy => (mem_zone.mp hy).1) (fun _ _ => ?_) ?_
  · exact Finset.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (h.disjoint hb)
      (mem_zone.mp hx).2 (mem_zone.mp hy).2
  filter_upwards [hk] with i hi
  filter_upwards [hi] with n hn
  exact hn.zone h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
