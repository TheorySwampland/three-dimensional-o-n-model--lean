module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo

/-! For a given point and chain depth, the integration variable ranges over its geometric shell. The inverse volume cancels the scale of the inserted primary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

abbrev Root := Wide × ℕ × Flow.Family
abbrev Level := Root × ℕ
abbrev SiteAt := Level × Point 2

def root (p : Root) := entry p.2.1 p.2.2

def word (F : Frame κ) (T : Tuning κ) (p : Level) := F.husk T (root p.1,p.2)

def location (F : Frame κ) (T : Tuning κ) (p : SiteAt) : Place :=
  (p.1.1.1,word F T p.1,F.around T.fine (word F T p.1) p.2)

def domain (F : Frame κ) (T : Tuning κ) := {p : SiteAt | ((root p.1.1,p.1.2),p.2) ∈ F.shells T}

def density (F : Frame κ) (T : Tuning κ) (p : SiteAt) :=
  (domain F T).indicator (fun z => ((location F T z).2.2.2.val^3)⁻¹) p

theorem measurable_root : Measurable root := by
  have h : Measurable (fun x : ℕ × Flow.Family => entry x.1 x.2) :=
    measurable_from_prod_countable_right Start.Contact.measurable_entry
  exact h.comp measurable_snd

theorem measurable_word (F : Frame κ) (T : Tuning κ) : Measurable (word F T) :=
  (F.measurable_husk T).comp ((measurable_root.comp measurable_fst).prodMk measurable_snd)

theorem measurable_location (F : Frame κ) (T : Tuning κ) : Measurable (location F T) :=
  ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    (((measurable_word F T).comp measurable_fst).prodMk ((F.measurable_around _).comp
      (((measurable_word F T).comp measurable_fst).prodMk measurable_snd)))

theorem measurable_domain (F : Frame κ) (T : Tuning κ) : MeasurableSet (domain F T) :=
  ((((measurable_root.comp measurable_fst).prodMk measurable_snd).comp
    measurable_fst).prodMk measurable_snd) (F.measurableSet_shells T)

theorem measurable_density (F : Frame κ) (T : Tuning κ) : Measurable (density F T) :=
  (((measurable_subtypeVal.comp (measurable_location F T).snd.snd.snd).pow_const 3).inv).indicator
    (measurable_domain F T)

theorem nonempty_word (F : Frame κ) (T : Tuning κ) (p : Level) : (word F T p).1 ≠ 0 := by
  change (root p.1).1.1 + (_ + 1) ≠ 0
  omega

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
