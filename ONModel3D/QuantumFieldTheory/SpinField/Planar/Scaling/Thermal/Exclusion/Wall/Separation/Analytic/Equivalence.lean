module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Widths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Borel

/-! Equality in the physical mirror planes makes two signed local
readings interchangeable even against exterior angular tests. The
initial observation costs may have any fixed polynomial growth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian StatisticalMechanics
open scoped Topology
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (prediction_sub_le_of_integrable)
open Detection.Mixing (borel borel_ae borel_norm)
open Detection.Positive.Cross (backward)
open Detection.Positive.Transfer (plane)
open Stiffness.Markov (given)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {X Y : ι → Stress.Fixed.Observable} {p : ℕ} {C D : ℝ}

theorem borel_sub {F G : Stress.Fixed.Observable} (hf : IsBoundedObservable F)
    (hg : IsBoundedObservable G) (j : ℕ) :
    borel j (F-G) = borel j F - borel j G := by
  have he : given Detection.Positive.Transfer.law (plane j) (F-G) =ᵐ[vacuum]
      given Detection.Positive.Transfer.law (plane j) F - given Detection.Positive.Transfer.law (plane j) G :=
    condExp_sub (hf.integrable Detection.Positive.Transfer.law) (hg.integrable Detection.Positive.Transfer.law) _
  apply Lp.ext
  filter_upwards [borel_ae (hf.sub hg) j,borel_ae hf j,borel_ae hg j,
    Lp.coeFn_sub (borel j F) (borel j G),(backward j).quasiMeasurePreserving.ae he]
    with σ h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
  exact h₅

theorem Widths.sub (hx : Widths l N p C X) (hy : Widths l N p D Y) (hn : Tendsto N l atTop) :
    Widths l N p (C+D) (fun i => X i - Y i) := by
  intro s hs hu
  have hr : Tendsto (fun i => ⌊s*N i⌋₊) l atTop := (tendsto_nat_floor_mul_atTop _ hs).comp hn
  filter_upwards [hx s hs hu,hy s hs hu,hr.eventually (eventually_gt_atTop 0)] with i hi hj hk
  refine ⟨hi.1.sub hj.1,fun _ _ he => congrArg₂ (· - ·) (hi.2.1 he) (hj.2.1 he),?_⟩
  refine (mul_le_mul_of_nonneg_left (prediction_sub_le_of_integrable hk hi.1.1 hj.1.1
    (hi.1.integrable _) (hj.1.integrable _)) (by positivity : 0 ≤ s^p)).trans ?_
  rw [mul_add]
  exact add_le_add hi.2.2 hj.2.2

theorem small_of_planes (hx : Widths l N p C X) (hy : Widths l N p D Y)
    (hn : Tendsto N l atTop) (hc : 0 < C+D)
    (he : ∀ δ : ℝ, 0 < δ → δ < 1/2 → Tendsto (fun i =>
      dist (borel ⌊δ*N i⌋₊ (X i)) (borel ⌊δ*N i⌋₊ (Y i))) l (𝓝 0)) :
    Small l N (fun i => X i - Y i) := by
  refine ⟨p,C+D,Nat.cast_nonneg _,hc,?_,?_⟩
  · intro δ hδ hd
    rw [Real.rpow_natCast]
    exact hx.sub hy hn δ hδ (by linarith)
  intro δ hδ hd
  refine (he δ hδ hd).congr' ?_
  have hh : δ ≤ 1 := by linarith
  filter_upwards [hx δ hδ hh,hy δ hδ hh,(hx.sub hy hn) δ hδ hh] with i hi hj hk
  rw [dist_eq_norm,← borel_sub hi.1 hj.1,borel_norm hk.1 hk.2.1 le_rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
