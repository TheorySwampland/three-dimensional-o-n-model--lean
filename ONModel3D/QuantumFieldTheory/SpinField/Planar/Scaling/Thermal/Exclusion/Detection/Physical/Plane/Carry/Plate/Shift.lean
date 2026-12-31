module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Vertical
import Mathlib.Tactic.Abel

/-! A positive time displacement decreases the height of the observing plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Analytic (borel_sub)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (step)
open Detection.Mixing (borel borel_zero)
open Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Equator.Peak.Wall.Width (Reading)
open Equator.Rigid.Special.WallFilter (borel_smul)
open Delete.Exterior (radius_limit time_order)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading
open QFTInfra.LatticeMaximalCorrelation (shift_shift)
open scoped Topology

namespace Flux

theorem borel_displaced {X : Probe} (hX : IsBoundedObservable X) {k q : ℕ} (hk : k ≤ q) :
    borel q (moveReading (Pi.single 2 (k:ℤ)) X) = borel (q-k) X := by
  apply Lp.ext
  refine (borel_zero (hX.translate _) _).trans (EventuallyEq.trans ?_ (borel_zero hX _).symm)
  have he : moveReading (-(Pi.single 2 (q:ℤ) : Site)) (moveReading (Pi.single 2 (k:ℤ)) X) =
      moveReading (-(Pi.single 2 ((q-k:ℕ):ℤ) : Site)) X := by
    rw [shift_shift,Int.ofNat_sub hk,Pi.single_sub]
    congr 1
    abel
  exact EventuallyEq.of_eq (congrArg (Stiffness.Markov.given Detection.Positive.Transfer.law
    (Detection.Positive.Transfer.plane 0)) he)

variable {l : Filter ℕ} {P : Fiber} {C : Frame P l} {N : ℕ → ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {R t : ℝ} {X Y : ℕ → Probe} {x y : H}

theorem read_sub (hx : Reading C N j X R x) (hy : Reading C N j Y R y)
    (hb : ∀ᶠ i in l, IsBoundedObservable (X i)) (hc : ∀ᶠ i in l, IsBoundedObservable (Y i)) :
    Reading C N j (fun i => X i - Y i) R (x-y) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨u-v,map_sub j u v,fun q hq => ?_⟩
  have h := (hu q hq).add (hv q hq)
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hb,hc] with i hi hi'
  rw [borel_sub hi hi',map_sub]
  exact dist_sub_sub_le ..

theorem read_smul (hx : Reading C N j X R x)
    (hb : ∀ᶠ i in l, IsBoundedObservable (X i)) (a : ℝ) :
    Reading C N j (fun i => a • X i) R (a • x) := by
  obtain ⟨u,rfl,hu⟩ := hx
  refine ⟨a • u,map_smul j a u,fun q hq => ?_⟩
  have h := (hu q hq).const_mul ‖a‖
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hb] with i hi
  rw [borel_smul hi,map_smul,dist_smul₀]

theorem read_step (hn : Tendsto N l atTop) (ht : 0 < t) (ht' : t < R)
    (hx : Reading C N j X (R-t) x) (hy : Reading C N j X R y)
    (hb : ∀ᶠ i in l, IsBoundedObservable (X i)) :
    Reading C N j (fun i => step t (N i) 2 (X i)) R (t⁻¹ • (x-y)) := by
  let k (i : ℕ) := ⌊t*N i⌋₊
  let Y (i : ℕ) := moveReading (Pi.single 2 (k i:ℤ)) (X i)
  have hc : ∀ᶠ i in l, IsBoundedObservable (Y i) := hb.mono fun i hi => hi.translate _
  have hm : Reading C N j Y R x := by
    obtain ⟨u,rfl,hu⟩ := hx
    refine ⟨u,rfl,fun q hq => ?_⟩
    obtain ⟨h₁,h₂⟩ := time_order hn (radius_limit hn ht) hq ht'
    refine (hu _ h₂).congr' ?_
    filter_upwards [h₁,hb] with i hi hi'
    unfold Y k
    rw [borel_displaced hi' hi.le]
  exact read_smul (read_sub hm hy hc hb) ((hc.and hb).mono fun _ h => h.1.sub h.2) t⁻¹

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
