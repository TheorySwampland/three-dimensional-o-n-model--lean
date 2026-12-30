module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing a fixed splitting inside the cluster commutes with
the stress limit along the collar. The only uniform bound needed
is local boundedness on a compact support. -/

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
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

open Flux (charge density enlarge enlarge_smooth enlarge_compact enlarge_slope)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth)
open Selection.Network.Mobius.Table (place)
open Thermal.Exclusion.Detection

variable {d : ℝ} {η : Fin n → Mark} {w : H} {q : ℕ → ℕ} {Z : Table}

variable {K : Set (Point 2)}

private theorem compact_bound {F : ℝ → Point 2 → ℝ} {f : Point 2 → ℝ}
    (hc : IsCompact K)
    (h : ∀ y ∈ K, Tendsto (fun p : Point 2 × ℝ => F p.2 p.1)
      (𝓝[K] y ×ˢ 𝓝[>] 0) (𝓝 (f y))) :
    ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ y ∈ K, ‖F e y‖ ≤ C := by
  refine hc.induction_on (p := fun L => ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ y ∈ L, ‖F e y‖ ≤ C)
    ⟨0,.of_forall fun _ _ hy => hy.elim⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨C,hC⟩
    exact ⟨C,hC.mono fun _ he y hy => he y (hs hy)⟩
  · rintro _ _ ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨max A B,?_⟩
    filter_upwards [hA,hB] with e ha hb y hy
    exact hy.elim (fun h => (ha y h).trans (le_max_left _ _))
      (fun h => (hb y h).trans (le_max_right _ _))
  · intro y hy
    obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp
      ((h y hy).norm.eventually_le_const (lt_add_one _))
    exact ⟨{y | p y},hp,‖f y‖+1,hq.mono fun _ he _ hy => hpq hy he⟩

private theorem compact_integral {F : ℝ → Point 2 → ℝ} {f : Point 2 → ℝ}
    (hc : IsCompact K) (hm : ∀ᶠ e in 𝓝[>] (0:ℝ), Continuous (F e))
    (hz : ∀ y ∉ K, f y = 0 ∧ ∀ e, F e y = 0)
    (h : ∀ y ∈ K, Tendsto (fun p : Point 2 × ℝ => F p.2 p.1)
      (𝓝[K] y ×ˢ 𝓝[>] 0) (𝓝 (f y))) :
    Tendsto (fun e => ∫ y, F e y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  obtain ⟨C,hC⟩ := compact_bound hc h
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => C)
    (hm.mono fun _ he => he.aestronglyMeasurable) ?_
    ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet) ?_
  · filter_upwards [hC] with e he
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact he y hy
    rw [Set.indicator_of_notMem hy,(hz y hy).2 e,norm_zero]
  · refine .of_forall fun y => ?_
    by_cases hy : y ∈ K
    · have ht : Tendsto (fun _ : ℝ => y) (𝓝[>] (0:ℝ)) (𝓝[K] y) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,.of_forall fun _ => hy⟩
      exact (h y hy).comp (ht.prodMk tendsto_id)
    rw [(hz y hy).1]
    exact tendsto_const_nhds.congr fun e => ((hz y hy).2 e).symm

def shell (d : ℝ) := tsupport (fderiv ℝ (enlarge d))

theorem shell_compact (hd : 0 < d) : IsCompact (shell d) :=
  ((enlarge_compact hd).fderiv ℝ).isCompact

theorem shell_bounds (hd : 0 < d) (hy : y ∈ shell d) : d ≤ ‖y‖ ∧ ‖y‖ ≤ 2*d :=
  ⟨enlarge_slope hd hy,enlarge_bound hd (tsupport_fderiv_subset ℝ hy)⟩

theorem charge_limit {T : ℝ → Point 2 → Tensor} {S : Point 2 → Tensor}
    (hd : 0 < d) (hm : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ y ∈ shell d, ContinuousAt (T e) y)
    (h : ∀ y ∈ shell d, ∀ i j, Tendsto (fun p : Point 2 × ℝ => T p.2 p.1 i j)
      (𝓝[shell d] y ×ˢ 𝓝[>] 0) (𝓝 (S y i j))) (a : ℝ) :
    Tendsto (fun e => charge (T e) (velocity a) (enlarge d)) (𝓝[>] 0)
      (𝓝 (charge S (velocity a) (enlarge d))) := by
  unfold charge
  refine compact_integral (shell_compact hd)
    (hm.mono fun _ he => Flux.density_continuous (enlarge_smooth d)
      (velocity_smooth a).continuous he) ?_ ?_
  · intro y hy
    have hz : fderiv ℝ (enlarge d) y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [density,hz]
  intro y hy
  unfold density
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have ht := ((enlarge_smooth d).continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := QFTInfra.CFT.axis i))
  have hv := (continuous_apply j).comp (velocity_smooth a).continuous
  exact (((ht.mul hv).continuousWithinAt (s := shell d) (x := y)).tendsto.comp tendsto_fst).mul
    (h y hy i j)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
