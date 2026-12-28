module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Regular

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh transpose_integrable)
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

/-! Interchanging two nested stress fluxes. The outer vector field
acts on the inner stress. Its density derivative integrates to zero,
while transport of the cutoff gives an empty charge. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

open Shell.Visitor (Schedule)
variable {R : ℕ → ℕ+} {Δ B C : ℝ}

theorem Flat.transport_zero (hflat : Flat y g) (V : Point 2 → Point 2) (i : Fin m) :
    transport V g =ᶠ[𝓝 (y i)] fun _ => 0 := by
  obtain ⟨c,hc⟩ := hflat i
  filter_upwards [hc.eventuallyEq_nhds] with p hp
  rw [transport,hp.fderiv_eq]
  simp

theorem tensor_bracket (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (he : Empty H τ) (l : Fin m → ι) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hv : Killing V) (hW : ContDiff ℝ ∞ W) (hw : Killing W)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hflat : Flat y g) :
    (∫ x, ∑ a, ∑ b, weight W g x a b / 2 *
      tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) V 0 (Insertion.pair (a,b))) =
    -charge H τ l y (VectorField.lieBracket ℝ V W) g := by
  have hcg : HasCompactSupport (transport V g) :=
    IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _) (transport_support V g)
  have hf := transport_smooth hV hg
  have hf' : Flat y (transport V g) := fun i => ⟨0,hflat.transport_zero V i⟩
  have hz := he l hy hW hw hf hcg (hflat.transport_zero V)
  obtain ⟨hd,hd'⟩ := density_integral hV (smooth_T (τ := τ) (l := l) hH hy hW hg hflat)
    (compact_T hc)
  have hi := integrable (τ := τ) (l := l) hH hy hW hf hcg hf'
  have hj := integrable (τ := τ) (l := l) hH hy (bracket_smooth hV hW) hg hc hflat
  calc
    _ = ∫ x, densityDerivative V (fun p => T H τ l y (weight W g p) p) x -
          T H τ l y (weight W (transport V g) x) x -
          T H τ l y (weight (VectorField.lieBracket ℝ V W) g x) x := by
      refine integral_congr_ae ?_
      filter_upwards [eventually_all.mpr (fun i => volume.ae_ne (y i))] with x hx
      have hi : Function.Injective (Fin.cons x y) := Fin.cons_injective_iff.mpr
        ⟨by rintro ⟨i,hi⟩; exact hx i hi.symm,hy⟩
      exact action_density hn hs hH hτ l hi hV hv hW hg hflat
    _ = _ := by
      unfold charge at hz ⊢
      refine (integral_sub (hd.sub hi) hj).trans ?_
      simp only [Pi.sub_apply,integral_sub hd hi,hd',hz,sub_zero,zero_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
