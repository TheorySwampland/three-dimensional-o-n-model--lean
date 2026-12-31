module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Absorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The adjusted columns converge jointly in the prescribed moment
and in their spatial layers. Linearity follows from the finite columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

def amplitude (d C e : ℝ) := 2*charge d C + C*C*(exp (e+d/2)+1)

def budget (α d C e : ℝ) := C+seriesCost α (amplitude d C e)

theorem amplitude_nonneg (d e : ℝ) (hC : 0 ≤ C) : 0 ≤ amplitude d C e := by
  unfold amplitude charge
  positivity

theorem budget_pos (d e : ℝ) (hα : 0 < α) (hC : 0 < C) : 0 < budget α d C e :=
  add_pos_of_pos_of_nonneg hC (seriesCost_nonneg hα (amplitude_nonneg d e hC.le))

namespace Frame

variable {f : Frame x F}

def Crude (f : Frame x F) (k : ℕ) (c C e : ℝ) : Prop :=
  ∀ (n : ℕ) (z : F), Slim x.strict k c (C*exp (e*n)*‖z‖) ((x.step^n) (f.seed z))

theorem Crude.forward (h : f.Crude k c C e) (hi : f.Inverse d C) (hC : 0 ≤ C)
    (z : F) (n : ℕ) :
    Slim x.strict k c (C*C*‖z‖*exp ((e+d/2)*n)) (f.column z n) := by
  refine (h n _).mono le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (hi n _) (by positivity : 0 ≤ C*exp (e*n))).trans_eq ?_
  rw [add_mul,Real.exp_add]
  ring

theorem Crude.difference (h : f.Crude k c C e) (hi : f.Inverse d C) (hk : 2 ≤ k)
    (hC : 0 ≤ C) (z : F) (n : ℕ) :
    Slim x.strict k c (C*C*(exp (e+d/2)+1)*‖z‖*exp ((e+d/2)*n))
      (Spectrum.delta (f.column z) n) := by
  rw [Spectrum.delta,sub_eq_add_neg]
  refine ((h.forward hi hC z (n+1)).add (by omega) ((h.forward hi hC z n).neg (by omega))).mono
    le_rfl (le_of_eq ?_)
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

theorem Crude.slim (h : f.Crude k c C e) (hi : f.Inverse d C) (hh : f.Decay k d C)
    (hk : 2 ≤ k) (hC : 0 ≤ C) (ha : α ≤ d/2) (hs : Spectrum.Separates (d/2) c (e+d/2) α)
    (z : F) (n : ℕ) :
    Slim x.strict k α (amplitude d C e*‖z‖*exp (-(α*n))) (Spectrum.delta (f.column z) n) := by
  have hm := hh.increment hi hC z 0 n
  simp only [pow_zero,one_apply_eq_self,Nat.add_zero,Nat.cast_zero,mul_zero,neg_zero,
    Real.exp_zero,mul_one] at hm
  have hb := charge_nonneg d hC
  refine (Spectrum.absorb (by omega) ha hs (by positivity) (by positivity)
    (h.difference hi hk hC z n) hm).mono le_rfl (le_of_eq ?_)
  unfold amplitude
  ring

structure Lift (f : Frame x F) (k : ℕ) (α P : ℝ) where
  linear : F →ₗ[ℝ] Hilbert p
  converges : ∀ z, Tendsto (f.column z) atTop (𝓝 (linear z))
  smooth : ∀ z, Slim x.strict k α (P*‖z‖) (linear z)
  tail : ∀ z (n : ℕ), Slim x.strict k α (P*‖z‖*exp (-(α*n))) (linear z - f.column z n)

theorem lift (h : f.Crude k c C e) (hi : f.Inverse d C) (hh : f.Decay k d C)
    (hk : 2 ≤ k) (hC : 0 ≤ C) (hα : 0 < α) (ha : α ≤ d/2) (hc : α ≤ c)
    (hs : Spectrum.Separates (d/2) c (e+d/2) α) :
    Nonempty (f.Lift k α (budget α d C e)) := by
  have h₀ (z : F) : Slim x.strict k c (C*‖z‖) (f.column z 0) := by
    simpa only [f.column_zero,pow_zero,one_apply_eq_self,Nat.cast_zero,mul_zero,
      Real.exp_zero,mul_one] using h 0 z
  have h₁ (z : F) := Spectrum.combine_deltas (x := x) (G := f.column z)
    hk hα (mul_nonneg (amplitude_nonneg d e hC) (norm_nonneg z)) (h₀ z)
    (h.slim hi hh hk hC ha hs z)
  choose V ht hv he using h₁
  let U : F →ₗ[ℝ] Hilbert p :=
    { toFun := V
      map_add' := fun z w => tendsto_nhds_unique (ht (z+w))
        (((ht z).add (ht w)).congr fun i => (f.column_add z w i).symm)
      map_smul' := fun a z => tendsto_nhds_unique (ht (a • z))
        (((ht z).const_smul a).congr fun i => (f.column_smul a z i).symm) }
  refine ⟨U,ht,fun z => ?_,fun z n => ?_⟩
  · exact (hv z).mono (le_min hc le_rfl) (le_of_eq (by unfold budget seriesCost; ring))
  · exact (he z n).mono le_rfl (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg z))).trans_eq
        (by unfold budget seriesCost; ring)) (Real.exp_pos _).le)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
