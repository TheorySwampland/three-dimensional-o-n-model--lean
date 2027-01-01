module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Ungated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Identity

/-! The physical chart rates are chosen before selecting a
visit or a subsequence. Its raw response uses the same frame,
optical cutoff and scalar readings as the exchange identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature
open Stress.Fixed.Construction.Mesh
open Equator.Quiet.Profile.Primitive (Control)
open scoped Topology

structure Room (g : Control) (δ C₀ b b₄ b₂ b_f b_h b_x C : ℝ) : Prop where
  exponent : b ∈ Ioc 0 δ
  width : 16*b ≤ g.c
  outer : b₄ ∈ Ioc 0 (δ*b)
  inner : b₂ ∈ Ioc 0 (δ*b₄)
  field : b_f ∈ Ioc 0 (δ*b₂)
  sensor : b_h ∈ Ioc 0 (δ*b_f)
  annulus : b_x ∈ Ioc 0 (δ*b_h)
  factor : C₀ ≤ C

variable {Y : ℝ → FieldLaw 2} {F O : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b₀ : ℝ → ℝ} {t₀ γ : ℝ} {E : Correction Y F O m b₀ t₀} {χ : Cutoff}

def Physical (ν : Grid.Law) (V : ℝ → Fin 3 → Observable)
    (X : ℝ → ℝ → ℝ → Observable) (G : Identity E χ γ) (b b₄ b₂ b_f b_h b_x C : ℝ) : Prop :=
  ∀ z : ℕ → Sample, (∀ i, Sample.Valid E (z i)) → Tendsto (Sample.depth ∘ z) atTop atTop →
    Tendsto (Sample.ν ∘ z) atTop (𝓝 0) →
    let w := Lattice.limits E z b₂ b b₄ b_f C
    let H := Lattice.frame ν V X z w
    ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop →
      ∀ t ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] t) →
        ∀ᶠ i in u, G.diff (z i).L (z i).R (z i).j (y i).1 (y i).2 =
          Lattice.raw (H i) (w i) (atStep E (z i)) b_x b_h (y i).1 (y i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
