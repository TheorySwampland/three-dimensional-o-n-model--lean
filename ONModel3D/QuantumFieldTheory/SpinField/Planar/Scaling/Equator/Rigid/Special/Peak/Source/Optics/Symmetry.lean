module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exchange the two fixed labels before integrating each
magnetic word. This works for arbitrary source and length
functions and does not require regularity at a chart pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Decay (Mask)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    {x y : Point 2} {n : ℕ}

def exchange (n : ℕ) : Equiv.Perm (Fin (2+n)) :=
  Equiv.swap (Fin.castAdd n (0:Fin 2)) (Fin.castAdd n (1:Fin 2))

theorem exchange_append {α : Type*} (a b : α) (z : Fin n → α) :
    Fin.append ![a,b] z ∘ exchange n = Fin.append ![b,a] z := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    fin_cases j <;> simp [exchange]
  intro j
  have h₀ : Fin.natAdd 2 j ≠ Fin.castAdd n (0:Fin 2) := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_zero] at he
    omega
  have h₁ : Fin.natAdd 2 j ≠ Fin.castAdd n (1:Fin 2) := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_one] at he
    omega
  rw [Function.comp_apply,exchange,Equiv.swap_apply_of_ne_of_ne h₀ h₁,Fin.append_right,Fin.append_right]

variable (ht : Tendsto t u atTop)
include ht

theorem swap_value (hx : x ≠ y) (k l : Symbol) (f : Point 2 → ℝ) :
    value A ![k,l] ![x,y] f = value A ![l,k] ![y,x] f := by
  have he : Function.Injective (![x,y] : Config 2 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx,hx.symm]
  refine tsum_congr fun n => congrArg (· / (n.factorial:ℝ)) (integral_congr_ae ?_)
  filter_upwards [clear_full he n] with z hz
  have hh := A.permute ht (Fin.append ![k,l] (fun _ : Fin n => some 0)) hz (exchange n)
  rw [exchange_append,exchange_append] at hh
  simp only [packet,external,hh]

theorem swap_joint (hx : x ≠ y) (f : Point 2 → ℝ) (k l : Symbol) (a b : Mask) :
    Decay.jointValue A f k l x y a b = Decay.jointValue A f l k y x b a := by
  have hp : Decay.perforate ![x,y] ![a,b] f = Decay.perforate ![y,x] ![b,a] f := by
    funext z
    simp only [Decay.perforate,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [Decay.jointValue,Decay.jointValue,Decay.two,Decay.two,normalized,normalized,hp,
    swap_value A ht hx,mul_comm (Decay.one ..)]

theorem swap_pair (hx : x ≠ y) (f : Point 2 → ℝ) (a b : Decay.Reading) :
    Decay.pair A f x y a b = Decay.pair A f y x b a := by
  simp only [Decay.pair,swap_joint A ht hx]
  ring

theorem symmetry (φ : ℝ → ℝ) (d : ℝ) (L : Point 2 → ℝ) (x y : Point 2) :
    result A φ d L x y = result A φ d L y x := by
  by_cases hx : x = y
  · rw [hx]
  unfold result compactPair
  congr 1
  funext w
  let c (z) := coefficientValue φ w.1 (intensity d L z) (L z)
  have hv := swap_pair A ht hx (intensity d L)
    (Decay.standard (exp (-w.1)) (exp (-w.2)) (c x))
    (Decay.standard (exp (-w.1)) (exp (-w.2)) (c y))
  rw [Decay.standard_eq,Decay.standard_eq] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
