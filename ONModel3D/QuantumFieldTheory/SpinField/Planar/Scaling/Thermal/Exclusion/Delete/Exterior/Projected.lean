module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Near

/-! The near and far representations and the two source bounds pass
to the independently averaged lattice pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Detection.Mixing (average averaged average_depends orbit_prediction orbit_eq)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L : ℝ}
  {P : ℝ × κ × ι → Wall.Pair} {a : κ → ℝ} {X : κ → ι → Wall.Observable}

theorem Near.averaged {α : Type*} {w : Filter α} {u : α → ℕ} {Q : α → Wall.Pair}
    (h : Near w u Q d) (hu : Tendsto u w atTop) :
    Near w u (fun i => Detection.Mixing.averaged (Q i)) d := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,fun s hs => ?_⟩
  filter_upwards [ha s hs,((tendsto_nat_floor_mul_atTop _ hs).comp hu).eventually
    (eventually_gt_atTop 0)] with i hi hp
  have h := orbit_prediction (.of_continuous (Q i).X.continuous) hi.1 hp
  rw [orbit_eq] at h
  exact ⟨average_depends hi.1,h.trans hi.2⟩

theorem Far.averaged {α : Type*} {w : Filter α} {u : α → ℕ} {Q : α → Wall.Pair}
    (h : Far w u Q) : Far w u (fun i => Detection.Mixing.averaged (Q i)) :=
  fun s hs => (h s hs).mono fun _ hi => average_depends hi

private theorem average_scale {A B : Wall.Observable} {c : ℝ}
    (h : ∀ σ, A σ = c * B σ) (σ : SpinConfiguration 2) :
    average A σ = c * average B σ := by
  rw [← orbit_eq,← orbit_eq,Detection.Mixing.orbit_apply,Detection.Mixing.orbit_apply]
  simp only [h]
  ring

theorem represented (h : Represents l m V d P) :
    Represents l m (projected V) d (fun z => averaged (P z)) :=
  h.mono fun _ hz => average_scale hz

theorem represented_near (h : Detection.Positive.Represents l m a d X P) :
    Detection.Positive.Represents l m a d (fun z i => average (X z i))
      (fun z => averaged (P z)) :=
  h.mono fun _ hz => average_scale hz

theorem rotated (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (ho : Far (limits l m) (fun z => N z.2.2) P)
    (hy : Represents l m V d P) (hd : Decay l m N V d C L)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) :
    ∃ A, SourceBounds (limits l m) (fun z => N z.2.2) (fun z => averaged (P z)) d A :=
  (hd.projected hn).sourceBounds ht hn (represented hy) (hx.averaged (lift hn)) ho.averaged

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
