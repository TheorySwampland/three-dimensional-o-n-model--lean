module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Calibration
import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section
noncomputable section

/-! Recover the physical arm from the normalized table at each
outer position. The dual is applied on the right before projection. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

def armForm (Y : Flow.Family → ℝ) (j : ℕ) (a b : ι) :=
  (F.ratio.val^3)^(j+1) * ∑ p : κ × κ,
    (∑ i, bridgeMatrix F Y (j+1) p.1 i * B.twin.form Y (i,p.2)) *
      (B.fold (a,p.1) * B.spread (p.2,b))

def armAt (j : ℕ) (a b : ι) (x : Table.Map F.Tone) :=
  armForm B (Flow.value F.cost F.period_pos (F.put o u.width x) u.width) j a b

def armRead (j : ℕ) (a b : ι) : Table.Map (ℕ × (ι × ι)) →L[ℝ] ℝ :=
  (1/2:ℝ)^j • ((1/2:ℝ)^j • Table.eval (j,a,b))

omit [Nonempty κ] in
theorem coefficient_eq (hp : F.Paid N F.bound) (Y : Flow.Family → ℝ)
    (j : ℕ) (a b : ι) :
    (1/2:ℝ)^j * ((1/2:ℝ)^j * B.coefficients.form Y (j,a,b)) =
      armForm B Y j a b := by
  have hd : B.coefficients.form Y (j,a,b) = ∑ p : κ × κ,
      B.ladder.form Y (j,p.1,p.2) * (B.fold (a,p.1) * B.spread (p.2,b)) :=
    Lag.folded_value Y B.ladder rfl B.fold B.spread j a b
  rw [hd,armForm,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have he : B.ladder.form Y (j,p.1,p.2) =
      F.rung (j+1) * ∑ i, bridgeMatrix F Y (j+1) p.1 i * B.twin.form Y (i,p.2) :=
    Lag.rung_value Y hp B.twin rfl j p.1 p.2
  rw [he,← compensation F j]
  simp only [mul_assoc]

omit [Nonempty κ] in
theorem actual_arm (hp : F.Paid N F.bound) :
    ∀ᶠ x in 𝓝 (F.slice o u.width), ∀ j a b,
      armRead j a b (B.rates u x) = armAt B u j a b x := by
  filter_upwards [Lag.sampled_value B.coefficients rfl u] with x hx j a b
  exact (congrArg (fun z : ℝ => (1/2:ℝ)^j * ((1/2:ℝ)^j * z)) (hx (j,a,b))).trans
    (coefficient_eq B hp _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Use the moving base of the measured table. A single neighborhood
works for all entries and all radial levels of the arm. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

open scoped ENNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}

def armSeries (a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι))))
    (x : Table.Map F.Tone) (j : ℕ) (b c : ι) :=
  (armRead j b c).compFormalMultilinearSeries (a.changeOrigin (x - F.slice o u.width))

omit [Nonempty κ] in
theorem arm_series (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) :
    ∀ᶠ s in l, ∀ j b c, HasFPowerSeriesAt (armAt B u j b c)
      (armSeries (o := o) u a (origin (p s)) j b c) (origin (p s)) := by
  obtain ⟨R,hR⟩ := ha
  filter_upwards [ho.eventually (Metric.eball_mem_nhds _ hR.r_pos),
    ho.eventually (eventually_eventually_nhds.mpr (actual_arm B u hp))] with s hs hh j b c
  have he : (‖origin (p s) - F.slice o u.width‖₊ : ℝ≥0∞) < R := by
    simpa [eDist_eq_eNorm_sub] using! hs
  have ht := (armRead j b c).comp_hasFPowerSeriesOnBall (hR.changeOrigin he)
  rw [add_sub_cancel] at ht
  refine ht.hasFPowerSeriesAt.congr ?_
  exact hh.mono fun x hx => hx j b c

open FormalMultilinearSeries

theorem linear_compose {W T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (L : W →L[ℝ] ℝ)
    (t : FormalMultilinearSeries ℝ T W) (q : FormalMultilinearSeries ℝ X T)
    (n : ℕ) (x : Fin n → X) :
    (L.compFormalMultilinearSeries t).comp q n x = L (t.comp q n x) := by
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,
    compAlongComposition_apply,ContinuousLinearMap.compFormalMultilinearSeries_apply']


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The arm equation can be checked against the Taylor series of
the actual bridge and dual at the moving zero-order row. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {d : ℕ → ℕ}

abbrev ScalarArm (F : Frame κ) (ι : Type) :=
  ℕ → ι → ι → FormalMultilinearSeries ℝ (Table.Map F.Tone) ℝ

def ordinarySum (A : ScalarArm F ι) (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ) (s n : ℕ) (x y : X) (b : ι) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (d s), ∑ c,
    ((A j b c).comp (centered (p s)) i (fun _ => x)) *
      U (j*F.long+F.long) s (n-i) (fun _ => x) y c

set_option maxHeartbeats 900000 in
omit [Nonempty κ] in
theorem read_arms (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) :
    ∀ᶠ s in l, ∃ A : ScalarArm F ι,
      (∀ j b c, HasFPowerSeriesAt (armAt B u j b c) (A j b c) (origin (p s))) ∧
      ∀ U d n x y b, lag_sum F.long (atTable a (F.slice o u.width) p) U d s n x y b =
        ordinarySum A p U d s n x y b := by
  filter_upwards [arm_series B u hp ha ho] with s hs
  refine ⟨armSeries (o := o) u a (origin (p s)),hs,?_⟩
  intro U d n x y b
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
  rw [armSeries,linear_compose]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
