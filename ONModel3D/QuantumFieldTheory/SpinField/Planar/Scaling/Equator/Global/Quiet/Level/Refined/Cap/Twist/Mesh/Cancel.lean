module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Index
import Mathlib.Tactic.Ring

/-! Exact cancellation on every exterior self-adjoint test. This
identity is prior to the magnetic projection, the choice of a
primary mode, and the limit of the finite meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open Twist.Fan (before after angle)
open Cap.Local (ray response)

local notation "V₀" => Exact.outer q u t
variable {f : H → Finset (Finset ι) → ℝ}

open Finset

def terms (M : Set ℂ → VonNeumannAlgebra H) (Ω : H)
    (k N : ℕ) (p q u t b : ℝ) (D : ι → Set ℂ) (f : H → Finset (Finset ι) → ℝ) :
    Book.Index k N → H → ℝ :=
  let F := mass M Ω (Exact.outer q u t) b D f
  let W := Fan.window k (Exact.multiplier t)
  Book.entry (fun x => F x (ball 0 p)) (fun x => F x (ball 0 q))
    (fun j x => Book.step k N p q W (F x) j) (charge M Ω k p q t)

local notation "F₀" => terms M Ω k N p q u t b D f

variable [TopologicalSpace.SeparableSpace H]

theorem Row.cancel (r : Row M Ω k N p q u t b D f) (s : Setting M k N p q u t c)
    (Y : Cap.Row.self (outside M u).commutant) :
    ∑ i : Book.Index k N, Book.sign i * response (F₀ i) Ω (Y.val Ω) = 0 := by
  have he (x : H) (hx : Blend.Prepared (outside M u) Ω x) :
      ∑ i : Book.Index k N, Book.sign i * (F₀ i x) = 0 :=
    Book.cancel k N (fun F : H → ℝ => F x)
      (fun x => mass M Ω V₀ b D f x (ball 0 p))
      (fun x => mass M Ω V₀ b D f x (ball 0 q))
      (fun j x => Book.step k N p q (Fan.window k (Exact.multiplier t))
        (mass M Ω V₀ b D f x) j) (Mesh.charge M Ω k p q t) (r.balance s hx)
  have h₁ := he (Ω + Y.val Ω) ⟨1 + Y.val,add_mem (one_mem _) Y.property.1,by simp⟩
  have h₂ := he (Ω - Y.val Ω) ⟨1 - Y.val,sub_mem (one_mem _) Y.property.1,by simp⟩
  simp only [response,← mul_div_assoc,mul_sub,← Finset.sum_div,sum_sub_distrib,h₁,h₂,
    sub_zero,zero_div]

theorem Setting.cancel (s : Setting M k N p q u t c) (h : Input M Ω)
    (hb : 0 < b) (hu : b ≤ u/8) (ha : b ≤ Fan.width k N) :
    ∃ K : Finset ℂ, ∃ f,
      let D₀ := overlay V₀ (family k N p q t) b K
      Row M Ω k N p q u t b D₀ f ∧ ∀ Y : Cap.Row.self (outside M u).commutant,
        ∑ i : Book.Index k N, Book.sign i *
          response (terms M Ω k N p q u t b D₀ f i) Ω (Y.val Ω) = 0 := by
  obtain ⟨K,f,r⟩ := s.realize h hb hu ha
  exact ⟨K,f,r,r.cancel s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
