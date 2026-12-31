module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe

/-! At the finest generation the previous tasks have disclosed
raw angles. The sensor letters of the whole local box belong to
the initial record. The rim adds only exterior angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open scoped Classical
variable {Λ S H R : Finset Site} {W Y : Type} {x y : Draw Λ W}

def angles (W : Type) (S : Finset Site) : Evidence W :=
  { Evidence.empty W with pins := S }

def observed (H : Finset Site) (f : W → Y) : Evidence W :=
  { Evidence.record f with pins := H }

theorem angles_same : (angles W S).same x y ↔ ∀ i : ↥Λ, i.val ∈ S → x.1 i = y.1 i :=
  ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

theorem observed_same {f : W → Y} :
    (observed H f).same x y ↔ (∀ i : ↥Λ, i.val ∈ H → x.1 i = y.1 i) ∧ f x.2 = f y.2 :=
  ⟨fun h => ⟨h.1,Eq.symm h.2⟩,fun h => ⟨h.1,h.2.symm⟩⟩

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

def terminal (w : Weight Λ W) (f : W → Y) (H R S : Finset Site) : Probe Λ W where
  known := observed H f
  rim := angles W R
  extra := .empty W
  read := ((observed H f).join (angles W S)).reading
  ref := w

variable {f : W → Y} {w : Weight Λ W}

theorem terminal_known :
    (terminal w f H R S).known.same x y ↔
      (∀ i : ↥Λ, i.val ∈ H → x.1 i = y.1 i) ∧ f x.2 = f y.2 :=
  observed_same

theorem terminal_wall :
    (terminal w f H R S).wall.same x y ↔
      (terminal w f H R S).known.same x y ∧ (∀ i : ↥Λ, i.val ∈ R → x.1 i = y.1 i) :=
  Evidence.same_join.trans (and_congr_right fun _ => angles_same)

theorem terminal_read :
    (terminal w f H R S).read.view x = (terminal w f H R S).read.view y ↔
      (terminal w f H R S).known.same x y ∧ (∀ i : ↥Λ, i.val ∈ S → x.1 i = y.1 i) :=
  Evidence.view_eq.trans (Evidence.same_join.trans (and_congr_right fun _ => angles_same))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
