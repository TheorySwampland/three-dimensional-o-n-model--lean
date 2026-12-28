module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Parameter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separated closed components pay one width for each double label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open NonGaussian.Relative (block)
open NonGaussian.Relative.Weak (State Spaced source)
open NonGaussian.Bridge.Arm (labels labels_nil labels_cons relabel_labels)
open NonGaussian.Dipole.Label (doubles Far)
open NonGaussian.NearLeg (width width_pos)
open Twist.Row

open NonGaussian.Relative (Parameter parameter)
open NonGaussian.Encounter (mem_cube)

variable {ρ δ : ℝ} {m n s l : ℕ} {X Y : List Site} {o z : Site}

private theorem spacing (w : Parameter (XY.freeState betaChi) ρ m n)
    (hs : s = n+(l+1)) (hl : w.k+2 ≤ l) (hx : ∀ x ∈ X++Y, x ∈ block o s)
    (ha : (X++Y).Pairwise fun x y => (2:ℝ)^l ≤ dist x y) :
    ∃ t, Spaced (X++Y) t (w.D*2^(s-w.k)) (2^(s-w.k)) := by
  let r : ℕ := 2^(s-w.k)
  let t : Site := fun i => o i - (2*r:ℕ)
  refine ⟨t,by positivity,Nat.le_mul_of_pos_left _ w.pos,ha.imp ?_,?_⟩
  · intro x y h
    apply NonGaussian.Dipole.Label.Far.mono _ (w.inside hs hl)
    simpa only [Far,Nat.cast_pow,Nat.cast_ofNat] using h
  intro x h
  have he := (mem_cube.mp (hx _ h) 0).1
  have hh : (o 0:ℝ) ≤ x 0 := by exact_mod_cast he
  unfold Far
  rw [dist_comm]
  refine le_trans ?_ (dist_le_pi_dist x t 0)
  rw [Int.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  change ((2*r:ℕ):ℝ) ≤ (x 0:ℝ) - ((o 0 - (2*r:ℕ) : ℤ):ℝ)
  push_cast
  linarith only [hh]

/-- All auxiliary simple endpoints are absent for a closed component. -/
theorem lattice (w : Parameter (XY.freeState betaChi) ρ m n)
    (hρ : 0 ≤ ρ) (hs : s = n+(l+1)) (hl : w.k+2 ≤ l) (hz : z ∈ X)
    (he : X.length = Y.length) (hm : X.length + Y.length ≤ m)
    (hx : ∀ x ∈ X++Y, x ∈ block o s)
    (ha : (X++Y).Pairwise fun x y => (2:ℝ)^l ≤ dist x y) :
    NonGaussian.Dipole.corr (XY.freeState betaChi) (doubles X Y) ≤
      (w.C * (max 1 w.H)^m) * (width (XY.freeState betaChi) ρ s)^(X.length+Y.length) := by
  obtain ⟨t,g⟩ := spacing w hs hl hx ha
  have h := NonGaussian.Bridge.Chain.Adaptive.word_level g w.strong hz
    (T := X) (S := Y) (P := []) (N := []) hm (by simp) (by simp [he])
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    g.nodup (by simp) (by simp)
  simp only [NonGaussian.Dipole.Label.atSites,labels_nil,mul_one,div_one,
    NonGaussian.NearLeg.Label.price_nil] at h
  refine h.trans ?_
  have hc := zero_le_one.trans w.large
  have hw := (width_pos free_at_chi ρ s).le
  have hb := (w.amp free_at_chi hρ (i := s) (by omega)).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) hw)
  have hu := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hb
    (X.length+Y.length)
  rw [mul_pow (max 1 w.H)] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_max_left _ _) hm) (pow_nonneg hw _))) hc

/-- Choose the comparison tolerance after the maximum scale, uniformly over the graph,
its labels, and the size of the component up to the prescribed order. -/
theorem bound (hρ : 0 ≤ ρ) (hh : ρ < 3) (m n : ℕ) :
    ∃ (C : ℝ) (j : ℕ), 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
      (R : Rotor V E) (P : Site → V) {o : Site} {s l : ℕ}, s ≤ N →
      s = n+(l+1) → j ≤ l →
      Retain.Weak.Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) (block o s) δ →
      ∀ X Y : List Site, X.length = Y.length → X.length + Y.length ≤ m →
      (∀ x ∈ X++Y, x ∈ block o s) →
      (X++Y).Pairwise (fun x y => (2:ℝ)^l ≤ dist x y) →
      Component.value (Trail.erase R) (X.map P) (Y.map P) [] [] ≤
        C * (width (XY.freeState betaChi) ρ s)^(X.length+Y.length) := by
  obtain ⟨w⟩ := parameter free_at_chi hρ hh m n
  have hc := zero_le_one.trans w.large
  have hh' := w.positive
  have hC : 1 ≤ w.C * (max 1 w.H)^m + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨_,w.k+2,hC,?_⟩
  intro N
  obtain ⟨δ,hδ,h⟩ := Retain.Weak.uniform N (fun i ε =>
    ε ≤ min ((m:ℝ)+1)⁻¹ ((min 1 (width (XY.freeState betaChi) ρ i))^m))
    (fun i => by
      have := width_pos free_at_chi ρ i
      exact ⟨min ((m:ℝ)+1)⁻¹ ((min 1 (width (XY.freeState betaChi) ρ i))^m),
        by positivity,fun _ h => h⟩)
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P o s l hN hs hl hI X Y he hm hx ha
  rcases X with _|⟨z,T⟩
  · have : Y = [] := List.length_eq_zero_iff.mp he.symm
    subst Y
    rw [value_eq]
    simpa only [doubles,labels_nil,div_one,one_pow,State.one,List.length_nil,Nat.zero_add,
      pow_zero,mul_one] using hC
  obtain ⟨hu,hv⟩ := le_min_iff.mp (h hδ le_rfl s hN)
  have hw := (width_pos free_at_chi ρ s).le
  have he' := inv_anti₀ hδ hu
  rw [inv_inv] at he'
  have hn := (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hm) 1).trans he'
  have ht := comparison R P hI (List.mem_cons_self (a := z) (l := T)) hn hx
  rw [add_mul,one_mul]
  exact ht.trans (add_le_add (lattice w hρ hs hl (List.mem_cons_self) he hm hx ha)
    (hv.trans ((pow_le_pow_of_le_one (le_min zero_le_one hw) (min_le_left _ _) hm).trans
      (pow_le_pow_left₀ (le_min zero_le_one hw) (min_le_right _ _) _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle
