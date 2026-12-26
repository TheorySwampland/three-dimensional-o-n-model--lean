module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge

/-! Window tests use the true two-point function on the slab, including
the pair between the two windows. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak

open Pole (tip)

structure StrongAt (W : Windows) (Γ : Ring.Gauge) (b B : ℝ) (d : ℕ) : Prop where
  pos : 0 < B
  bound : ∀ x ∈ W.first.region ∪ W.second.region,
    Γ.kernel 0 x ≤ B ∧ Γ.kernel tip x ≤ B ∧
      1 ≤ b * Γ.kernel tip x - (d : ℝ) * b * Γ.kernel 0 x
  price : ∀ x ∈ W.first.region, ∀ y ∈ W.second.region,
    3 + 2*b*expense d B ≤
      8 / (d : ℝ) * (b * Γ.kernel x y) - 8 * ((d : ℝ) * b * B)^2

variable {W : Windows} {Δ b B : ℝ} {d : ℕ}

theorem Strong.general (h : Strong W Δ b B d) :
    StrongAt W (Ring.homogeneous Δ) b B d := ⟨h.pos,h.bound,h.price⟩

theorem StrongAt.original (h : StrongAt W (Ring.homogeneous Δ) b B d) :
    Strong W Δ b B d := ⟨h.pos,h.bound,h.price⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak
