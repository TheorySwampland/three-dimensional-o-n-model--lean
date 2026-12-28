module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square

/-! # A scheduled stress with arbitrary separated local spectators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (shift)
open Shell.Visitor (Schedule physical)
open Visitor (field unitShell)
open Construction.Mesh.Grid (centered)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {n : ℕ → ℕ} {Y : Fin m → PointSource n} {y : Config 2 m}
    {R : ℕ → ℕ+} {Δ B C : ℝ} {F : Tensor → Point 2 → ℝ}

/-- The spectators are held at their canonical sample sites. Only the
position of the single active stress needs to move. -/
def Sampled (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (Y : Fin m → PointSource n) (y : Config 2 m) (F : Tensor → Point 2 → ℝ) : Prop :=
  ∀ A : Tensor, A.IsSymm → ∀ x : Point 2, (∀ i, x ≠ y i) → ∀ ξ : ℕ → Site,
    Tendsto (fun j => position (mesh (n j)) (ξ j)) atTop (𝓝 x) →
    Tendsto (fun j => Transfer.productWord ν
      (Fin.cons ((PointSource.stress hn hs A).X j) (fun i => (Y i).X j))
      (Fin.cons (ξ j) (Stencil.site (mesh (n j)) ∘ y))) atTop (𝓝 (F A x))

def spectators (Y : Fin m → PointSource n) (y : Config 2 m) (j : ℕ) : Observable :=
  boxWord (Stencil.site (mesh (n j)) ∘ y) (fun i => (Y i).X j)

theorem spectators_priced (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (hy : Function.Injective y) :
    Priced n (spectators Y y) := by
  obtain ⟨ρ,hρ,hsep⟩ := separate hy
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hx := Stencil.tendsto_config ha (tendsto_const_nhds (x := y))
  refine family_priced ht hn hx hρ hsep (fun j i => (Y i).bounded j) ?_ ?_
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [(Y i).support_fraction hρ] with j hj
    exact dependsOn_box_mono hj ((Y i).support j)
  intro i
  obtain ⟨_,h⟩ := hd i
  exact h.bounded_at_radius hn ht hρ (PointSource.fraction_limit hn hρ)

theorem Sampled.pairing (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hF : Sampled ν hn hs Y y F) {A : Tensor} (hA : A.IsSymm) {x : Point 2}
    (hx : ∀ i, x ≠ y i) (ξ : ℕ → Site)
    (hξ : Tendsto (fun j => position (mesh (n j)) (ξ j)) atTop (𝓝 x)) :
    Tendsto (fun j => Gap.pairing ν (spectators Y y j)
      (shift (ξ j) (physical Δ B z (mesh (n j)) (R j) A))) atTop (𝓝 (F A x)) := by
  refine (hF A hA x hx ξ hξ).congr fun j => ?_
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,spectators,boxWord]
  exact mul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
