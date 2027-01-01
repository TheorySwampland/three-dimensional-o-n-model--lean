module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.DomainTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Locations
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Series

/-! Construct all compact charts before attaching their weights. The distant readings use the same stationary decoder as the central cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

open Equator.Rigid (normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior.Ball (values)
open Translation.Placement (Outer Cell Decoder Index tests margin bundle At)
open Selection.Letter.Packet.Field.Radial (System)
open Reading (groupedReader)
variable {A : Type} [Fintype A] {m : ℕ} {Δ : ℝ} {Q : FieldLaw 2}
    {W : Reader A} {a : Decoder Index A}

open Translation.Placement (install)
variable {s : ℕ → ℕ} {f : ℕ → Spacing}

structure Region (Q : FieldLaw 2) (W : Reader A) (Δ : ℝ) (m : ℕ)
    (a : Decoder Index A) (R : Resolution) (s : ℕ → ℕ) (f : ℕ → Spacing) where
  outer : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (zone R n (s n) (f n))
  placed : ∀ n, Exchange.Locations R (f n) Δ (index R n (s n)) (outer n)
  decode : ∀ n z hz hu, (outer n z hz hu).decoder = bundle Δ m a

theorem region (sy : System Q Δ) (ht : Meet.Restart.Tight W)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω)
    (m : ℕ) (R : Resolution) (h : ∀ n, margin n ≤ s n+1) (f : ℕ → Spacing) :
    Nonempty (Region Q W Δ m a R s f) := by
  choose g hg using fun n => distant sy ht ha m (h n) R (f n)
  exact ⟨⟨g,fun n => ⟨fun z hz hu => (hg n z hz hu).1,
    fun _ hz hu => (decode hz hu).2,injective _ _ _ _⟩,
    fun n z hz hu => (hg n z hz hu).2⟩⟩

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : ℕ → Translation.Tilt (Word A m)} (b : Region Q W Δ m a R s f)

def Region.read (n : ℕ) := install (b.outer n)

def Region.adjust (h : ∀ n, (T n).zone = zone R n (s n) (f n)) (n : ℕ) :
    Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone :=
  fun z hz hu => b.outer n z ((h n) ▸ hz) hu

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Region.placed_adjust (h : ∀ n, (T n).zone = zone R n (s n) (f n)) (n : ℕ) :
    Exchange.Locations R (f n) Δ (index R n (s n)) (b.adjust h n) := by
  refine ⟨?_,?_,?_⟩
  · exact fun z hz hu => (b.placed n).cap z ((h n) ▸ hz) hu
  · rw [h n]
    exact (b.placed n).far
  rw [h n]
  exact (b.placed n).unique

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Region.install_adjust (h : ∀ n, (T n).zone = zone R n (s n) (f n)) (n : ℕ) :
    install (b.adjust h n) = b.read n := by
  have aux (Z : Finset Site) (hz : Z = zone R n (s n) (f n)) :
      install (μ := normalizedLaw Q) (U := groupedReader W Δ m) (m := n) (N := s n)
        (Z := Z) (fun z he hu => b.outer n z (hz ▸ he) hu) = b.read n := by
    subst Z
    rfl
  exact aux _ (h n)

omit [Nonempty A] in
theorem Region.placement (h : ∀ n, (T n).zone = zone R n (s n) (f n))
    (hs : Tendsto s atTop atTop) (ht : Meet.Restart.Tight W)
    (hb : ∀ n, (T n).base = (b.read n).draw (normalizedLaw Q)) :
    Translation.Placement (normalizedLaw Q) (groupedReader W Δ m)
      (fun n => install (b.adjust h n)) T := by
  have hx : Translation.Placement.Installed (normalizedLaw Q) (groupedReader W Δ m)
      s (fun n => install (b.adjust h n)) T :=
    .of_forall fun n => ⟨_,rfl⟩
  exact hx.placement hs (Reading.grouped_tight ht Δ m) fun n => by
    rw [b.install_adjust h n,hb]

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
