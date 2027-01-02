module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Catalogue

/-! Full-sector cancellation expressed entirely through the
local forms. This identity is suitable for common-package transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

open Cell (envelope)
open Subchart (clip single)
open Twist.Mesh (outside mass)

variable {κ p q u t b a δ : ℝ} {k N : ℕ}
    {f : H → Finset (Finset ι) → ℝ}

variable {i₀ o₀ : Bool → ℝ} {L : ℕ → Set ℂ}

local notation "V₀" => Exact.outer q u t
local notation "D₀" => clip V₀ D
local notation "W₀" => Fan.window k (Exact.multiplier t)
local notation "F₀" => mass M Ω V₀ b D₀ f

variable [TopologicalSpace.SeparableSpace H] {d : ℝ}

local notation "W" => terms M Ω κ b D k N p q t i₀ o₀ L
local notation "Z" => Mesh.terms M Ω k N p q u t b D₀ f

theorem Catalogue.equal (w : Catalogue M Ω κ b D k N p q u t i₀ o₀ L)
    (r : Mesh.Row M Ω k N p q u t b D₀ f) (h : p ≤ q)
    (hx : Blend.Prepared (Mesh.outside M u) Ω x) (a : Book.Index k N) :
    W a x = Z a x := by
  rcases a with (d|j|⟨n,j⟩)
  · cases d
    · exact w.roots r h hx false
    exact w.roots r h hx true
  · exact w.step r h hx j.isLt
  rfl

theorem Catalogue.cancel (w : Catalogue M Ω κ b D k N p q u t i₀ o₀ L)
    (r : Mesh.Row M Ω k N p q u t b D₀ f) (s : Mesh.Setting M k N p q u t d)
    (Y : Cap.Row.self (Mesh.outside M u).commutant) :
    ∑ a : Book.Index k N, Book.sign a * Local.response (W a) Ω (Y.val Ω) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (r.cancel s Y)
  intro a _
  have he {x : H} := w.equal r s.strip.order (x := x)
  rw [Local.response,Local.response,
    he (x := Ω + Y.val Ω) ⟨1 + Y.val,add_mem (one_mem _) Y.property.1,by simp⟩ a,
    he (x := Ω - Y.val Ω) ⟨1 - Y.val,sub_mem (one_mem _) Y.property.1,by simp⟩ a]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
