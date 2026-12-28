module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A four-block rim starts the exploration. The available depth
is proportional to the distance remaining after the initial footprint
has been included. The number of starting blocks is quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {m n : ℕ}

theorem guard (h : m+16 ≤ n) :
    Probe.Guard (domain n) (rim n) (box m) (depth m n) := by
  refine ⟨Finset.disjoint_sdiff,?_,Cut.box_subset (by omega),?_⟩
  · intro v hv u hu hd
    have hx : ‖v‖ ≤ (↑(n-4):ℝ) := mem_box_norm.mp hv
    rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat] at hx
    exact Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr
      (by linarith only [norm_le_norm_sub_add u v, hd, hx]), hu⟩
  · intro u hu o ho
    have hx := mem_box_norm.mp hu
    have hy : (↑(n-4):ℝ) < ‖o‖ :=
      lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp ho).2)
    rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat] at hy
    have hz := norm_le_norm_sub_add o u
    rw [norm_sub_rev] at hz
    have ht : 8*(depth m n : ℝ)+8+m ≤ n := by
      exact_mod_cast (show 8*depth m n+8+m ≤ n by unfold depth; omega)
    linarith only [hx,hy,hz,ht]

theorem rim_card (h : 4 ≤ n) :
    ((rim n).card : ℝ) ≤ 96 * (1+(n:ℝ))^2 := by
  have hl : domain n ⊆ box n := Cut.box_subset (by omega)
  rw [rim, Finset.card_sdiff_of_subset hl, Nat.cast_sub (Finset.card_le_card hl),
    domain, box_card, box_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  have hn : (4:ℝ) ≤ n := by exact_mod_cast h
  linarith only [hn]

def rate := Probe.decay / 32

theorem rate_pos : 0 < rate := div_pos Probe.decay_pos (by norm_num)

def prefactor (C : ℝ) := (1 + 96 * (Real.exp Probe.charge + 2*C)) * Real.exp (Probe.decay/2)

theorem prefactor_pos {C : ℝ} (hC : 0 < C) : 0 < prefactor C := by
  unfold prefactor
  positivity

theorem short {C : ℝ} (hC : 0 < C) (h : n < m+16) :
    1 ≤ prefactor C * (1+(n:ℝ))^2 * Real.exp (-(rate * ((n:ℝ)-m))) := by
  have h₁ : 1 ≤ 1+96*(Real.exp Probe.charge+2*C) := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ (1+(n:ℝ))^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hn : (n:ℝ) < m+16 := by exact_mod_cast h
  have he : 1 ≤ Real.exp (Probe.decay/2) * Real.exp (-(rate * ((n:ℝ)-m))) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left hn.le Probe.decay_pos.le]
  unfold prefactor
  refine (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) he).trans_eq ?_
  ring

theorem long {C : ℝ} (hC : 0 < C) (h : m+16 ≤ n) :
    let k := depth m n
    let s : ℝ := (rim n).card
    Real.exp (-(Probe.decay * k)) *
      (s * Real.exp Probe.charge + 2 * (s * (C * Real.exp (Probe.decay/2*k)))) ≤
        prefactor C * (1+(n:ℝ))^2 * Real.exp (-(rate * ((n:ℝ)-m))) := by
  intro k s
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hδ := Probe.decay_pos
  have he : 1 ≤ Real.exp (Probe.decay/2*k) := Real.one_le_exp (by positivity)
  have hx : (n:ℝ) ≤ m + 16*(k:ℝ) + 16 := by
    exact_mod_cast (show n ≤ m + 16*k + 16 by unfold k depth; omega)
  have hh : Real.exp (-(Probe.decay*k)) * Real.exp (Probe.decay/2*k) ≤
      Real.exp (Probe.decay/2) * Real.exp (-(rate * ((n:ℝ)-m))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left hx hδ.le]
  have ht : s * (Real.exp Probe.charge + 2*C) ≤
      (1 + 96 * (Real.exp Probe.charge + 2*C)) * (1+(n:ℝ))^2 := by
    refine (mul_le_mul_of_nonneg_right (rim_card (show 4 ≤ n by omega))
      (by positivity : 0 ≤ Real.exp Probe.charge + 2*C)).trans ?_
    linarith only [sq_nonneg (1+(n:ℝ))]
  have hi := le_mul_of_one_le_right (by positivity : 0 ≤ s * Real.exp Probe.charge) he
  unfold prefactor
  refine (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ ((mul_le_mul ht hh (by positivity) (by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
