module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Interior

/-! Approximate upper comparisons on an intact chart of an arbitrary finite graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak

open MeasureTheory NonGaussian
open NonGaussian.Relative.Weak (State)
open NonGaussian.Encounter NonGaussian.NearLeg NonGaussian.Threshold
open NonGaussian.Dipole.Label (Far)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J : State}
  {A Z : Finset Site} {δ ε : ℝ}

/-- Local comparisons with an absolute tolerance. Only finitely many
source lengths enter at fixed tolerance. -/
structure Strong (ν : ProbabilityMeasure (SpinConfiguration 2)) (J : State)
    (A : Finset Site) (δ : ℝ) : Prop where
  pair : ∀ x ∈ A, ∀ y ∈ A, J.pair x y ≤ twoPoint ν (x-y) + δ
  visit : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ A, J.visit x u v ≤ Bridge.fourPoint ν x x u v + δ
  source : ∀ X Y : List Site, ((X.length+Y.length : ℕ):ℝ) ≤ δ⁻¹ →
    (∀ z ∈ X++Y, z ∈ A) → ∀ u ∈ A, ∀ v ∈ A,
    J.read (Relative.Weak.source X Y u v) ≤ Dipole.corr ν (Relative.Weak.source X Y u v) + δ

structure Interior (ν : ProbabilityMeasure (SpinConfiguration 2)) (J : State)
    (A : Finset Site) (δ : ℝ) : Prop extends Strong ν J A δ where
  lower : ∀ x ∈ A, ∀ y ∈ A, twoPoint ν (x-y)/2 ≤ J.pair x y

theorem Strong.mono (h : Strong ν J A δ) (hδ : 0 < δ) (hle : δ ≤ ε) : Strong ν J A ε :=
  ⟨fun x hx y hy => (h.pair x hx y hy).trans (add_le_add le_rfl hle),
   fun x hx u hu v hv => (h.visit x hx u hu v hv).trans (add_le_add le_rfl hle),
   fun X Y hn hs u hu v hv =>
     (h.source X Y (hn.trans (inv_anti₀ hδ hle)) hs
       u hu v hv).trans (add_le_add le_rfl hle)⟩

theorem Strong.restrict (h : Strong ν J A δ) (hz : Z ⊆ A) : Strong ν J Z δ :=
  ⟨fun x hx y hy => h.pair x (hz hx) y (hz hy),
   fun x hx u hu v hv => h.visit x (hz hx) u (hz hu) v (hz hv),
   fun X Y hn hs u hu v hv => h.source X Y hn (fun z h => hz (hs z h)) u (hz hu) v (hz hv)⟩

theorem Interior.mono (h : Interior ν J A δ) (hδ : 0 < δ) (hle : δ ≤ ε) :
    Interior ν J A ε :=
  ⟨h.toStrong.mono hδ hle,h.lower⟩

theorem Interior.restrict (h : Interior ν J A δ) (hz : Z ⊆ A) : Interior ν J Z δ :=
  ⟨h.toStrong.restrict hz,fun x hx y hy => h.lower x (hz hx) y (hz hy)⟩

theorem Strong.of_interior (h : Relative.Weak.Interior ν J A) (hδ : 0 ≤ δ) :
    Strong ν J A δ :=
  ⟨fun x hx y hy => le_add_of_le_of_nonneg (h.pair x hx y hy) hδ,
   fun x hx u hu v hv => le_add_of_le_of_nonneg (h.visit x hx u hu v hv) hδ,
   fun X Y _ hs u hu v hv => le_add_of_le_of_nonneg (h.source X Y hs u hu v hv) hδ⟩

theorem Interior.of_interior (h : Relative.Weak.Interior ν J A) (hδ : 0 ≤ δ) :
    Interior ν J A δ :=
  ⟨Strong.of_interior h hδ,h.lower⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak
