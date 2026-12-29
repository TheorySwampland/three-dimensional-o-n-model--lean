module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
import Mathlib.Tactic.Linarith

/-! The same scalar approximation holds for a word and its reflected
word. At a puncture the nonradial kernel changes sign, so that scalar
drops out exactly, including the quadratic part of the velocity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Trace.Motion (special)
open Discrete (Raw)

variable {ν : Mesh.Grid.Law} {n m R : ℕ} {U : Raw} {a : Spacing}

theorem apart_flip {x : Fin n → Site} (hx : Apart x R) : Apart (flip ∘ x) R := by
  intro i j hij
  simp only [Function.comp_apply,dist_eq_norm,← flip_sub,flip_norm]
  simpa only [dist_eq_norm] using hx hij

theorem shell_split (ν : Mesh.Grid.Law) (a : Spacing) (U : Raw) (l : Fin n → Fin 2)
    (x : Fin n → Site) (m : ℕ) (c : Site) (p : Point 2) :
    shell ν a U l x m c (increment a p) =
      special.weight p * shell ν a U l x m c (linear a) +
        shell ν a U l x m c (remainder a p) := by
  simp only [shell,kernel_split,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem shell_odd (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (a : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site) (m : ℕ) (c : Site) (p : Point 2) :
    shell ν a U l (flip ∘ x) m (flip c) (remainder a p) =
      -shell ν a U l x m c (remainder a p) := by
  symm
  simp only [shell,← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun z _ => flip z) (fun _ hz => flip_mem_offsets hz)
    (fun _ _ _ _ e => flip_involutive.injective e)
    (fun z hz => ⟨flip z,flip_mem_offsets hz,flip_involutive z⟩) ?_
  intro z _
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← flip_add,moment_reflect hν hU,kernel_odd]
  have hs : (sign i * sign j)^2 = 1 := by rw [mul_pow,sign_sq,sign_sq,one_mul]
  linear_combination kernel a m (remainder a p) i j z *
    Discrete.moment ν l x (fun ω => U ω i j) (c+z) * hs

theorem cancel (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    {p : Point 2} {b E : ℝ} (l : Fin n → Fin 2) (x : Fin n → Site)
    (hx : Apart x R) (k : Fin n)
    (h : ∀ y : Fin n → Site, Apart y R →
      |shell ν a U l y m (y k) (remainder a p) - b * spinMoment ν l y| ≤ E) :
    |shell ν a U l x m (x k) (remainder a p)| ≤ E := by
  have h₁ := h x hx
  have h₂ := h _ (apart_flip hx)
  rw [Function.comp_apply,shell_odd hν hU,spin_reflect hν] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
