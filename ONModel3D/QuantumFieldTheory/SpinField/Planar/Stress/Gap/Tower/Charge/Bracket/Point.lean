module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Identity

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

/-! The local tensor action consists of a density derivative, a
transported cutoff and the charge of the vector-field bracket. The
transported cutoff vanishes near every fixed spectator. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

open Shell.Visitor (Schedule)
variable {R : ℕ → ℕ+} {Δ B C : ℝ}

def actionDensity (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V W : Point 2 → Point 2) (g : Point 2 → ℝ)
    (x : Point 2) : ℝ :=
  ∑ a, ∑ b, weight W g x a b / 2 *
    tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) V 0 (Insertion.pair (a,b))

theorem weight_correction (hV : ContDiff ℝ ∞ V) (hv : Killing V)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g)
    (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (x : Point 2) :
    -T H τ l y (weightRate V W g x) x + T H τ l y (variation V x (weight W g x)) x =
      -T H τ l y (weight W (transport V g) x) x -
        T H τ l y (weight (VectorField.lieBracket ℝ V W) g x) x := by
  have h : -weightRate V W g x + variation V x (weight W g x) =
      -weight W (transport V g) x - weight (VectorField.lieBracket ℝ V W) g x := by
    ext a b
    exact weight_bracket hV hv hW hg x a b
  have he := congrArg (matrixRead H τ l y x) h
  rw [map_add,map_neg,map_sub,map_neg] at he
  exact he

theorem action_split (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V W : Point 2 → Point 2)
    (g : Point 2 → ℝ) (x : Point 2) :
    actionDensity H τ l y V W g x =
      (∑ a, ∑ b, weight W g x a b / 2 *
        (fderiv ℝ (H (m+1) (Fin.cons (τ (a,b)) l))
          (Fin.cons x y) (Pi.single 0 (V x)) +
          (∑ i, jac V x i i) * H (m+1) (Fin.cons (τ (a,b)) l) (Fin.cons x y))) +
      ∑ a, ∑ b, weight W g x a b / 2 *
        T H τ l y (variation V x (Insertion.pair (a,b))) x := by
  simp only [actionDensity,tensorAction,T,Fin.cons_zero,Fin.update_cons_zero,
    mul_add,Finset.sum_add_distrib]

theorem action_density (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (l : Fin m → ι) (hi : Function.Injective (Fin.cons x y))
    (hV : ContDiff ℝ ∞ V) (hv : Killing V) (hW : ContDiff ℝ ∞ W)
    (hg : ContDiff ℝ ∞ g) (hflat : Flat y g) :
    actionDensity H τ l y V W g x =
      densityDerivative V (fun p => T H τ l y (weight W g p) p) x -
        T H τ l y (weight W (transport V g) x) x -
        T H τ l y (weight (VectorField.lieBracket ℝ V W) g x) x := by
  rw [action_split,weighted_variation hn hs hH hτ l hi]
  have hc := weight_correction hV hv hW hg H τ l y x
  suffices (∑ a, ∑ b, weight W g x a b / 2 *
        (fderiv ℝ (H (m+1) (Fin.cons (τ (a,b)) l))
          (Fin.cons x y) (Pi.single 0 (V x)) +
          (∑ i, jac V x i i) * H (m+1) (Fin.cons (τ (a,b)) l) (Fin.cons x y))) =
      densityDerivative V (fun p => T H τ l y (weight W g p) p) x -
        T H τ l y (weightRate V W g x) x by
    rw [this]
    linarith only [hc]
  rw [densityDerivative,T_directional hH hi l hW hg hflat V]
  simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
