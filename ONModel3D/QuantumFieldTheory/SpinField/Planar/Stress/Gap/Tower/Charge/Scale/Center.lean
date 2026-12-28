module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action

/-!
# A homogeneous charge at a translated insertion

In the local coordinates of a marked point the velocity becomes
homogeneous. Scaling the derivative of the translated cutoff yields
the same shell weight as at the origin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window window_center window_zero scaled_smooth scaled_compact)
open WardFlux.Single (Killing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {t s h : ℝ}

open Visitor.Global (scaled)

variable {p : Point 2} {g : Point 2 → ℝ}

theorem weight_offset (V : Point 2 → Point 2) (p : Point 2)
    (hr : 0 < r) (u : Point 2) :
    weight (fun x => V (x-p)) (scaled p r) (p+u) = weight V (window 0 hr) u := by
  have he : scaled p r = fun x => window 0 hr (x-p) := by
    funext x
    simp only [Visitor.Global.window_apply,scaled,sub_zero]
  ext a b
  simp only [weight,he,fderiv_comp_sub,add_sub_cancel_left]

theorem charge_atPoint (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (i : ι) (l : Fin m → ι) (p : Point 2) (y : Config 2 m) (hr : 0 < r)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x) :
    charge H τ (Fin.cons i l) (Fin.cons p y) (fun x => V (x-p)) (scaled p r) =
      Flux.atPoint H i τ (weight V Visitor.cutoff) k r p l y := by
  have hz (u : Point 2) (hu : u ∉ unitShell) :
      T H τ (Fin.cons i l) (Fin.cons p y) (weight V Visitor.cutoff u) (p+r • u) = 0 := by
    rw [unit_weight_zero V hu,T_zero]
  change _ = r^(2+k) * ∫ u in unitShell,
    T H τ (Fin.cons i l) (Fin.cons p y) (weight V Visitor.cutoff u) (p+r • u)
  rw [charge,WardFlux.integral_scale_shift _ p hr,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [weight_offset V p hr]
  simp only [T,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc,← mul_div_assoc,weight_scale hr hv]
  ring

theorem isolates_head (hr : 0 < r) (hy : ∀ j, 2*r < radius (y j - p)) :
    Isolates (Fin.cons p y) 0 (scaled p r) := by
  refine ⟨scaled_smooth ..,scaled_compact _ hr,?_,?_⟩
  · rw [Fin.cons_zero]
    exact window_center p hr
  intro j hj
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j =>
    rw [Fin.cons_succ]
    exact window_zero hr (hy j)

theorem Empty.atPoint (hE : Empty H τ) (hH : PointSource.Joint ν Y H)
    (i : ι) (l : Fin m → ι) (hi : Function.Injective (Fin.cons p y))
    (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ q : ℝ, 0 < q → ∀ x, V (q • x) = q^k • V x)
    (hr : 0 < r) (hy : ∀ j, 2*r < radius (y j - p))
    (hg : Isolates (Fin.cons p y) 0 g) :
    charge H τ (Fin.cons i l) (Fin.cons p y) (fun x => V (x-p)) g =
      Flux.atPoint H i τ (weight V Visitor.cutoff) k r p l y := by
  have hk : Killing (fun x => V (x-p)) := by
    intro x
    have hj (a b : Fin 3) : WardFlux.jac (fun u => V (u-p)) x a b =
        WardFlux.jac V (x-p) a b := by
      unfold WardFlux.jac
      rw [fderiv_comp_sub (f := fun w => V w a)]
    obtain ⟨d,hd⟩ := hK (x-p)
    exact ⟨d,fun a b => by rw [hj,hj]; exact hd a b⟩
  rw [← charge_atPoint H τ i l p y hr hv]
  exact hE.equal hH _ hi (hV.comp (contDiff_id.sub contDiff_const)) hk hg
    (isolates_head hr hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
