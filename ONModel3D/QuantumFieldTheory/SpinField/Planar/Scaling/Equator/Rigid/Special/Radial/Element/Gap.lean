module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Position
import Mathlib.Tactic.Linarith

/-! The time gaps alone provide a uniform separation of the central
insertion from both words and of all their individual letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical NonGaussian Filter QFTInfra.Foundation
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place_time)
open scoped Topology

variable {m n : ℕ} {s : Fin m → ℝ} {d : Fin n → ℝ} {a b : ℝ}

theorem uniform_gap (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d) (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin (m+n) → Plane,
      let x : Config 2 (m+n+1) := Fin.cons (planePoint z) (Y s d a b y)
      ∀ i j, i ≠ j → 10*(r+r) < dist (x i) (x j) := by
  let τ : Fin (m+n+1) → ℝ :=
    Fin.cons 0 (Fin.append (fun i => -(a+s i)) (fun i => b+d i))
  have hτ : Function.Injective τ := by
    refine Fin.cons_injective_iff.mpr ⟨?_, Fin.append_injective_iff.mpr
      ⟨fun _ _ h => hi (add_left_cancel (neg_injective h)), fun _ _ h => hj (add_left_cancel h), ?_⟩⟩
    · rintro ⟨i, he⟩
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left] at he
        linarith [hs i]
      | right i =>
        rw [Fin.append_right] at he
        linarith [ht i]
    · intro i j he
      linarith [hs i, ht j]
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10*(r+r) < dist (τ i) (τ j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hne => (hne hij).elim
    have hc : Continuous fun r : ℝ => 10*(r+r) :=
      continuous_const.mul (continuous_id.add continuous_id)
    have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (hl.eventually_lt_const (by simpa using dist_pos.mpr (hτ.ne hij))).mono fun _ h _ => h
  obtain ⟨r, hr, h'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and h).exists
  refine ⟨r, hr, fun y => ?_⟩
  intro x
  have ht' (i) : x i 0 = τ i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [x, τ, Fin.cons_succ, Y, place_time]
  intro i j hij
  refine (h' i j hij).trans_le ?_
  change dist (τ i) (τ j) ≤ dist (x i) (x j)
  rw [dist_eq_norm, dist_eq_norm, ← ht', ← ht']
  exact norm_le_pi_norm (x i - x j) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
