module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word

/-!
# A single reflected reading on a joint limit

Choose one common extraction for all finite words, including any
auxiliary countable family. The derivative classification only needs
the two occurrences of the original source in that limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace PointSource

variable {ι κ : Type} {V : ι → PointSource n} {H : Collection ι} {φ : ℕ → ℕ}

theorem Joint.along (h : Joint ν V H) (hφ : Tendsto φ atTop atTop) :
    Joint ν (fun i => (V i).along hφ) H :=
  ⟨h.analytic, fun {_} hβ {_} l I => h.converges (hφ.comp hβ) l I⟩

theorem Joint.restrict (h : Joint ν V H) (f : κ → ι) :
    Joint ν (V ∘ f) (fun m l => H m (f ∘ l)) :=
  ⟨fun {_} l {_} hy => h.analytic (f ∘ l) hy,
   fun {_} hβ {_} l I => h.converges hβ (f ∘ l) I⟩

def image (u : ℝ) : Point 2 := (2 * u) • axis (d := 2) 2

theorem image_ne (hu : 0 < u) : image u ≠ 0 := by
  apply smul_ne_zero (by positivity)
  intro he
  simpa [axis] using congrFun he 2

theorem image_distinct (hu : 0 < u) :
    Function.Injective (![0, image u] : Config 2 2) :=
  Matrix.injective_pair_iff_ne.mpr (image_ne hu).symm

theorem image_limit (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (fun k => position (mesh (n k)) ∘ ![0, twice ⌊u * n k⌋₊]) atTop
      (𝓝 (![0, image u] : Config 2 2)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · change Tendsto (fun k => position (mesh (n k)) 0) atTop (𝓝 0)
    have hz (a : Spacing) : position a 0 = 0 := by funext k; simp [position]
    simp only [hz]
    exact tendsto_const_nhds
  · exact twice_limit hn hu

theorem Joint.mirror (h : Joint ν V H) (i j : ι) (hn : Tendsto n atTop atTop)
    (hu : 0 < u) :
    Tendsto (fun k => mixed ν ((V i).X k) ((V j).X k) 0 (twice ⌊u * n k⌋₊))
      atTop (𝓝 (H 2 ![i,j] ![0, image u])) := by
  simpa only [reading, Transfer.productWord, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mixed] using! h.tendsto ![i,j] (image_distinct hu) (image_limit hn hu)

end PointSource

/-- It is enough to rule out a nonzero limit at a single mirror.
The test can be restricted to sequences where the limit exists. -/
theorem CubicReduction.of_mirror (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree 3 →
      Z.Invisible ν Q → ∀ u : ℝ, 0 < u → u < 1 → ∀ b : ℝ,
      Tendsto (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop (𝓝 b) →
        b = 0) : CubicReduction ν Q c := by
  intro n hn Z hd hi u hu hu'
  obtain ⟨φ, hφ, H, hH⟩ := PointSource.exists_joint (V := fun _ : Unit => Z.source)
    (p := fun _ => 3) hν ht hn (fun _ => hd.source)
  have hh := hH.mirror () () (hn.comp hφ.tendsto_atTop) hu
  have hz := h _ (hn.comp hφ.tendsto_atTop) _ (hd.along hφ.tendsto_atTop)
    (hi.along hφ.tendsto_atTop) u hu hu' _ hh
  rw [hz] at hh
  exact ⟨φ, hφ, Gradient.of_zero hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
