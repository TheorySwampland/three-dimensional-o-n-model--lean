module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Actual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Bayes

/-! Differentiate the actual normalized letter ratio via its
unnormalized numerator. The common denominator cancels in full series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (unitTest)
open Center Finset MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype ι] [DecidableEq ι] {q : Letters A} {k : ℕ} {K : Channel (width k) A}
    {hk : K.push q = q} {e : Estimates hk}

def rowEuler {E : Type*} [AddCommGroup E] [Module ℝ E] (j : ι) (F : (ι →₀ ℕ) → E)
    (d : ι →₀ ℕ) := (d j : ℝ) • F d

omit [Fintype ι] in
theorem euler_convolve (j : ι) (P Q : Row ι hk) :
    rowEuler j (convolve P Q) = convolve (rowEuler j P) Q + convolve P (rowEuler j Q) := by
  funext d
  simp only [rowEuler,convolve,smul_sum,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have h : (d j : ℝ) = (a.1 j : ℝ)+(a.2 j : ℝ) := by
    rw [← mem_antidiagonal.mp ha,Finsupp.add_apply,Nat.cast_add]
  rw [h,add_smul]
  congr 1
  · exact ((map_smul (multiply (Q a.2)) _ _).trans
      (congrArg ((a.1 j:ℝ) • ·) (times_comm _ _))).symm.trans (times_comm _ _)
  exact (map_smul (multiply (P a.1)) _ _).symm

private theorem euler_entry (j : ι) {h : Row ι hk} (h₀ : h 0 = 0) :
    rowEuler j (boltzmann e h h₀).entry =
      convolve (rowEuler j h) (boltzmann e h h₀).entry := by
  let H (t : ℝ) (d : ι →₀ ℕ) := t^(d j) • h d
  have hH (t : ℝ) : H t 0 = 0 := by simp [H,h₀]
  have hh (d : ι →₀ ℕ) : Radial d.degree (fun t => H t d) := Radial.power (Finsupp.le_degree j d) _
  funext d
  have he := boltzmann_velocity e H hH hh d 1
  have hE (t : ℝ) (a : ι →₀ ℕ) :
      (boltzmann e (H t) (hH t)).entry a = t^(a j) • (boltzmann e h h₀).entry a :=
    entry_dilation (e := e) j t h₀ a
  change velocity (fun t => (boltzmann e (H t) (hH t)).entry d) 1 =
    ∑ a ∈ antidiagonal d, times (velocity (fun t => t^(a.1 j) • h a.1) 1)
      ((boltzmann e (H 1) (hH 1)).entry a.2) at he
  simp_rw [hE,dilation_velocity,one_pow,one_smul] at he
  exact he

private theorem euler_numerator (j : ι) {h : Row ι hk} (h₀ : h 0 = 0)
    (i : Site) (x : ↥({i} : Finset Site) → A) :
    let N := fun d => numeratorLetter e i x ((boltzmann e h h₀).entry d)
    rowEuler j N = convolve N (fun d => atLetter e i x (rowEuler j h d)) := by
  intro N
  funext d
  have he := congrArg (fun F : Row ι hk => numeratorLetter e i x (F d)) (euler_entry (e := e) j h₀)
  change numeratorLetter e i x ((d j:ℝ) • (boltzmann e h h₀).entry d) =
    numeratorLetter e i x (convolve (rowEuler j h) (boltzmann e h h₀).entry d) at he
  rw [map_smul,convolve,map_sum] at he
  rw [convolve_comm]
  refine he.trans (sum_congr rfl fun a _ => ?_)
  rw [times_comm,numerator_product]
  exact times_comm _ _

omit [Fintype ι] in
private theorem convolve_swap (e : Estimates hk) (F G H : Row ι hk) :
    convolve F (convolve G H) = convolve G (convolve F H) := by
  rw [← convolve_assoc e,convolve_comm F G,convolve_assoc e]

theorem euler_letter_cross (j : ι) {h : Row ι hk} (h₀ : h 0 = 0)
    (i : Site) (p : (↥({i} : Finset Site) → A) → Row ι hk)
    (hp : ∀ x, (fun d => numeratorLetter e i x ((boltzmann e h h₀).entry d)) =
      convolve (p x) (fun d => eliminate e i ((boltzmann e h h₀).entry d)))
    (x y : ↥({i} : Finset Site) → A) :
    convolve (p y) (rowEuler j (p x)) - convolve (p x) (rowEuler j (p y)) =
      convolve (convolve (p x) (p y))
        (fun d => (atLetter e i x - atLetter e i y) (rowEuler j h d)) := by
  let C := fun d => eliminate e i ((boltzmann e h h₀).entry d)
  let N (a : ↥({i} : Finset Site) → A) := fun d => numeratorLetter e i a ((boltzmann e h h₀).entry d)
  let Z (a : ↥({i} : Finset Site) → A) := fun d => atLetter e i a (rowEuler j h d)
  have hn (a : ↥({i} : Finset Site) → A) : N a = convolve (p a) C := hp a
  have hN (a : ↥({i} : Finset Site) → A) : rowEuler j (N a) = convolve (N a) (Z a) :=
    euler_numerator j h₀ i a
  have add_right (P Q R : Row ι hk) : convolve P (Q+R) = convolve P Q + convolve P R := by
    rw [convolve_comm P (Q+R),convolve_add,convolve_comm Q P,convolve_comm R P]
  have hL (a b : ↥({i} : Finset Site) → A) :
      convolve (p b) (rowEuler j (N a)) =
      convolve C (convolve (p b) (rowEuler j (p a))) +
        convolve (convolve (p b) (p a)) (rowEuler j C) := by
    rw [hn,euler_convolve,add_right]
    congr 1
    · rw [convolve_comm (rowEuler j (p a)) C,convolve_swap e (p b) C]
    rw [convolve_assoc e]
  have hR (a b : ↥({i} : Finset Site) → A) :
      convolve (p b) (rowEuler j (N a)) =
        convolve C (convolve (convolve (p b) (p a)) (Z a)) := by
    rw [hN,hn,← convolve_assoc e (p b),← convolve_assoc e (p b),
      convolve_comm (convolve (p b) (p a)) C,convolve_assoc e]
  have he := congrArg₂ (· - ·) ((hL x y).symm.trans (hR x y)) ((hL y x).symm.trans (hR y x))
  rw [convolve_comm (p y) (p x),add_sub_add_right_eq_sub,← convolve_sub,← convolve_sub,
    ← convolve_sub] at he
  have hC : ∃ z, times z (C 0) = ⟨_,regular_one e⟩ := by
    refine ⟨unitTest e,?_⟩
    change times (unitTest e) (eliminate e i ((boltzmann e h h₀).entry 0)) = _
    rw [(boltzmann e h h₀).initial]
    change times (unitTest e) (eliminate e i (unitTest e)) = unitTest e
    rw [Meet.Restart.Layer.eliminate_unit]
    exact times_unit e _
  have he' := sub_eq_zero.mpr he
  rw [← convolve_sub] at he'
  exact sub_eq_zero.mp (cancel_convolve (e := e) hC he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
