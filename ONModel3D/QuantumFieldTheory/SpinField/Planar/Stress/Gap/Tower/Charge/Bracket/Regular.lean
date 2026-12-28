module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket.Flow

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

/-! Regularity of a tensor action with an annular weight. Its bare
kernel is only evaluated away from the spectator points. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι : Type} {Y : ι → PointSource n}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}
    {m : ℕ} {l : Fin m → ι} {y : Config 2 m} {x : Point 2}
    {V W : Point 2 → Point 2} {f g : Point 2 → ℝ}

theorem jac_continuous (hV : ContDiff ℝ ∞ V) (a b : Fin 3) :
    Continuous (fun p => jac V p a b) :=
  ((contDiff_pi.mp hV a).continuous_fderiv (by simp)).clm_apply continuous_const

theorem skew_continuous (hV : ContDiff ℝ ∞ V) (a b : Fin 3) :
    Continuous (fun p => skew V p a b) :=
  ((jac_continuous hV a b).sub (jac_continuous hV b a)).div_const _

theorem variation_continuous (hV : ContDiff ℝ ∞ V) (A : Tensor) (a b : Fin 3) :
    Continuous (fun p => variation V p A a b) := by
  simp only [variation,Matrix.sub_apply,Matrix.mul_apply]
  exact (continuous_finsetSum _ fun i _ => (skew_continuous hV a i).mul continuous_const).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (skew_continuous hV i b))

theorem action_continuous (hH : PointSource.Joint ν Y H) (hV : ContDiff ℝ ∞ V)
    (hi : Function.Injective (Fin.cons x y)) (l : Fin m → ι) (a b : Fin 3) :
    ContinuousAt (fun p => tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons p y)
      V 0 (Insertion.pair (a,b))) x := by
  have hq : Continuous (fun p : Point 2 => (Pi.single 0 (V p) : Config 2 (m+1))) := by
    refine continuous_pi fun j => ?_
    cases j using Fin.cases with
    | zero => simpa only [Pi.single_eq_same] using hV.continuous
    | succ j => simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]; exact continuous_const
  have hu (c : ι) := (hH.analytic (Fin.cons c l) hi).continuousAt.comp
    (f := fun p => (Fin.cons p y : Config 2 (m+1))) (prepend_smooth y).continuous.continuousAt
  have hd : ContinuousAt (fderiv ℝ (H (m+1) (Fin.cons (τ (a,b)) l))) (Fin.cons x y) :=
    ((hH.analytic (Fin.cons (τ (a,b)) l) hi).contDiffAt (n := ∞)).continuousAt_fderiv (by simp)
  simp only [tensorAction,Fin.cons_zero,Fin.update_cons_zero]
  refine ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_
  · exact (hd.comp (f := fun p => (Fin.cons p y : Config 2 (m+1)))
      (prepend_smooth y).continuous.continuousAt).clm_apply hq.continuousAt
  · exact (continuous_finsetSum _ fun i _ => jac_continuous hV i i).continuousAt.mul (hu _)
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((variation_continuous hV _ i j).div_const 2).continuousAt.mul (hu _)

theorem integrable_tensor_action (hH : PointSource.Joint ν Y H) (l : Fin m → ι)
    (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hflat : Flat y g)
    (a b : Fin 3) :
    Integrable (fun x => weight W g x a b / 2 *
      tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) V 0 (Insertion.pair (a,b))) := by
  let q (p : Point 2) := weight W g p a b / 2 *
    tensorAction H τ (Fin.cons (τ (a,b)) l) (Fin.cons p y) V 0 (Insertion.pair (a,b))
  have h₀ (p : Point 2) (hp : weight W g p = 0) : q p = 0 := by simp [q,hp]
  have hq : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ Set.range y
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [flat_weight_near hflat hp W] with s hs
      exact (h₀ s hs).symm
    exact ((component_weight_smooth hW hg a b).continuous.div_const 2).continuousAt.mul
      (action_continuous hH hV (Fin.cons_injective_iff.mpr ⟨hp,hy⟩) l a b)
  refine hq.integrable_of_hasCompactSupport (hc.mono' fun p hp => ?_)
  by_contra h
  exact hp (h₀ p (weight_zero W (notMem_tsupport_iff_eventuallyEq.mp h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
