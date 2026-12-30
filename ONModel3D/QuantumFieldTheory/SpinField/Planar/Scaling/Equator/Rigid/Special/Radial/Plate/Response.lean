module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Motion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! One additional stress at a variable position. Pairing with
a compactly supported tensor is continuous in both the marked
configuration and the distant physical test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open QFTInfra.CFT
open scoped ContDiff

variable {y : Point 2} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {W : Point 2 → Tensor} {K : Set (Point 2)}


def response (t : ℝ) (η : Fin n → Mark) (z : Config 2 n) (x : H) (y : Point 2) : Tensor :=
  Matrix.of fun i j => E.mixed t (Fin.cons (.inr (i,j)) η) (Fin.cons y z) x

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem response_apply (η : Fin n → Mark) (i j : Fin 3) :
    E.response t η z x y i j =
      E.mixed t (Fin.cons (.inr (i,j)) η) (Fin.cons y z) x := rfl

variable {E} in
theorem Witness.response (h : E.Witness t x Λ) (η : Fin n → Mark)
    (hz : E.Clear t (Fin.cons y z)) :
    E.response t η z x y = tensorAt Λ E.Δ E.W η z y := by
  ext i j
  exact h.mixed hz (Fin.cons (.inr (i,j)) η)

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem clear_pair_open (t : ℝ) (n : ℕ) :
    IsOpen {p : Config 2 n × Point 2 | E.Clear t (Fin.cons p.2 p.1)} :=
  (E.clear_open t _).preimage (cons_continuous continuous_snd continuous_fst)

theorem response_continuous (η : Fin n → Mark) (x : H)
    (hz : E.Clear t (Fin.cons y z)) :
    ContinuousAt (fun q : (Config 2 n × H) × Point 2 =>
      E.response t η q.1.1 q.1.2 q.2) ((z,x),y) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  let Z := fun q : (Config 2 n × H) × Point 2 => (Fin.cons q.2 q.1.1 : Config 2 (n+1))
  have hc : Continuous Z := cons_continuous continuous_snd (continuous_fst.comp continuous_fst)
  exact E.moving hz (Fin.cons (.inr (i,j)) η) (hc.tendsto ((z,x),y))
    ((continuous_snd.comp continuous_fst).tendsto _)

def action (t : ℝ) (η : Fin n → Mark) (z : Config 2 n) (x : H) (W : Point 2 → Tensor) : ℝ :=
  ∫ y, contraction (E.response t η z x y) (W y)

variable {E} in
theorem Witness.action (h : E.Witness t x Λ) (η : Fin n → Mark)
    (hs : ∀ y ∈ tsupport W, E.Clear t (Fin.cons y z)) :
    E.action t η z x W = ∫ y, contraction (tensorAt Λ E.Δ E.W η z y) (W y) := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ tsupport W
  · rw [h.response η (hs y hy)]
  simp [contraction,image_eq_zero_of_notMem_tsupport hy]

theorem action_continuous (η : Fin n → Mark) (x : H) (hw : Continuous W)
    (hc : HasCompactSupport W) (hs : ∀ y ∈ tsupport W, E.Clear t (Fin.cons y z)) :
    ContinuousAt (fun q : Config 2 n × H => E.action t η q.1 q.2 W) (z,x) := by
  obtain ⟨L,_,hl,h⟩ := Flux.tube (x := z) hc.isCompact (E.clear_pair_open t n) hs
  let f (q : Config 2 n × H) (y : Point 2) := contraction (E.response t η q.1 q.2 y) (W y)
  have he (q : Config 2 n × H) (y : Point 2) (hy : y ∉ tsupport W) : f q y = 0 := by
    simp [f,contraction,image_eq_zero_of_notMem_tsupport hy]
  have hf : ContinuousOn (Function.uncurry f) ((L ×ˢ Set.univ) ×ˢ Set.univ) := by
    rintro ⟨⟨u,x⟩,y⟩ hu
    apply ContinuousAt.continuousWithinAt
    by_cases hy : y ∈ tsupport W
    · have ht := E.response_continuous η x (h (a := (u,y)) ⟨hu.1.1,hy⟩)
      have hh := (hw.comp continuous_snd).continuousAt (x := ((u,x),y))
      dsimp only [Function.uncurry,f,contraction]
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (continuousAt_pi.mp (continuousAt_pi.mp ht i) j).mul
        (continuousAt_pi.mp (continuousAt_pi.mp hh i) j)
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    exact (continuous_snd.continuousAt.eventually
      ((isClosed_tsupport W).isOpen_compl.eventually_mem hy)).mono fun q hq => he _ _ hq
  exact (continuousOn_integral_of_compact_support hc.isCompact hf
    (fun q y _ => he q y)).continuousAt (by
      rw [nhds_prod_eq]
      exact prod_mem_prod hl Filter.univ_mem)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
