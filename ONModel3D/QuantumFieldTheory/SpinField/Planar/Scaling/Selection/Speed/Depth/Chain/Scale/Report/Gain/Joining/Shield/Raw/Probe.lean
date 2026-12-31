module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Middle

/-! Fix the local experiment once at each task. Its raw and middle
observations share a prefix and a prediction. The raw hit is a
function of the actual boundary and the prefix alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

namespace Evidence

def join (D F : Evidence W) : Evidence W where
  pins := D.pins ∪ F.pins
  code x y := D.code x y ∧ F.code x y
  equiv := ⟨fun _ => ⟨D.equiv.refl _,F.equiv.refl _⟩,
    fun h => ⟨D.equiv.symm h.1,F.equiv.symm h.2⟩,
    fun h g => ⟨D.equiv.trans h.1 g.1,F.equiv.trans h.2 g.2⟩⟩

theorem left (D F : Evidence W) : D.Adds (D.join F) :=
  ⟨subset_union_left,fun _ _ h => h.1⟩

theorem right (D F : Evidence W) : F.Adds (D.join F) :=
  ⟨subset_union_right,fun _ _ h => h.2⟩

theorem same_join {D F : Evidence W} {x y : (Pattern 2 Λ × W)} :
    (D.join F).same x y ↔ D.same x y ∧ F.same x y := by
  refine ⟨fun h => ⟨(D.left F).same h,(D.right F).same h⟩,?_⟩
  rintro ⟨hd,hf⟩
  exact ⟨fun i hi => (mem_union.mp hi).elim (hd.1 i) (hf.1 i),hd.2,hf.2⟩

theorem Adds.trans {D E F : Evidence W} (h : D.Adds E) (k : E.Adds F) : D.Adds F :=
  ⟨h.1.trans k.1,fun _ _ he => h.2 _ _ (k.2 _ _ he)⟩

end Evidence

variable [MeasurableSpace W]

structure Probe (Λ : Finset Site) (W : Type) [MeasurableSpace W] where
  known : Evidence W
  rim : Evidence W
  extra : Evidence W
  read : Reading (Pattern 2 Λ × W)
  ref : Weight Λ W

namespace Probe

variable (P : Probe Λ W) (θ : ℝ)

def wall := P.known.join P.rim
def fixed := P.known.join P.extra
def full := P.wall.join P.extra

variable [Fintype W] [MeasurableSingletonClass W]

def hit := P.read.hit (P.ref.posterior P.wall) (P.ref.posterior P.known) θ

def first (x : (Pattern 2 Λ × W)) := P.read.distance (P.ref.posterior P.fixed x) (P.ref.posterior P.known x)

theorem binary (x : (Pattern 2 Λ × W)) : P.hit θ x = 0 ∨ P.hit θ x = 1 := by
  unfold hit Reading.hit
  split <;> simp

theorem hit_eq {x y : (Pattern 2 Λ × W)} (h : P.wall.same x y) : P.hit θ x = P.hit θ y := by
  unfold hit Reading.hit
  rw [P.ref.same _ h,P.ref.same _ ((P.known.left P.rim).same h)]

theorem first_eq {x y : (Pattern 2 Λ × W)} (h : P.fixed.same x y) : P.first x = P.first y := by
  rw [first,first,P.ref.same _ h,P.ref.same _ ((P.known.left P.extra).same h)]

theorem detected (x : (Pattern 2 Λ × W)) : P.hit θ x = 1 ∨
    Frontier.Compare (P.ref.posterior P.wall x) (P.ref.posterior P.known x) P.read.view (θ/4) :=
  P.read.detected x

variable [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]

theorem bounded_hit : Frontier.Bounded (P.hit θ) := P.read.bounded_hit

theorem bounded_first : Frontier.Bounded P.first := P.read.bounded_distance

end Probe

open Frontier (Bounded Survey alarm bounded_alarm Middle)

variable [Fintype W] [MeasurableSingletonClass W] {T : Type} (P : T → Probe Λ W)
    (θ : ℝ) (C : T → Finset (Finset T))

def survey : Survey T (Pattern 2 Λ × W) where
  hit i := (P i).hit θ
  first i := (P i).first
  second i x := ∫ y, alarm (C i) (fun j => (P j).hit θ) y ∂(P i).ref.posterior (P i).fixed x
  report i f := ∀ x y, (P i).fixed.same x y → f x = f y
  choices := C

theorem second_report (i : T) : (survey P θ C).report i ((survey P θ C).second i) := by
  intro x y h
  simp only [survey,(P i).ref.same _ h]

theorem second_bounded (hj : ∀ j, Bounded ((P j).hit θ)) (i : T) :
    Bounded ((survey P θ C).second i) :=
  (bounded_alarm hj _).average _

theorem middle_probe (i : T) [IsProbabilityMeasure (P i).ref.law] :
    Middle (survey P θ C) (P i).ref.law i (P i).read.view θ
      ((P i).ref.posterior (P i).wall) ((P i).ref.posterior (P i).fixed)
      ((P i).ref.posterior (P i).full) ((P i).ref.posterior (P i).known) where
  tower := (P i).ref.tower ((P i).wall.left _)
  center := (P i).ref.forget ((P i).known.left _)
  stationary := (P i).ref.stationary _
  second _ := rfl
  first _ := (P i).read.compare
  marked x h := (P i).read.marked x h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
