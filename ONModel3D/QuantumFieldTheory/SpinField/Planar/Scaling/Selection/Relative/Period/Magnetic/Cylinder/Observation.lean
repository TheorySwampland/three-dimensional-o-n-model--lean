module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Pattern

/-! Cylinder observations for all letter patterns use one common
geometric rate in the magnetic chart. On point measures, each
observation is exactly a single reading of the assembled family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Network.Flow (Frame Wide)
open Network.Flow.Slot (Mass Local point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Finset

variable {κ A : Type} {F : Frame κ} {u R : ℝ}
local notation "X" => Network.Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

variable [Fintype A] (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2)
    (η : Wide) (o : F.Tables)

def alphabet (U : Y) (t : Letter.Pattern A) : W :=
  (layout F t.1 hp hu).product η hA hu (fun i => U (t.2 (t.1.equivFin.symm i)))

def observation (U : X → Y) (t : Letter.Pattern A) (x : X) :=
  read hA hu η o x (alphabet hA hp hu η (U x) t)

theorem geometric {U : X → Y} {z : X} (hU : AnalyticAt ℝ U z) :
    ∃ L > (0:ℝ), ∃ B : Letter.Pattern A → ℝ, (∀ t, 0 ≤ B t) ∧
      ∀ t, Strip.Geometric (observation hA hp hu η o U t) z L (B t) := by
  obtain ⟨L,hL,h⟩ := uniform hA hu η o hU
  choose B hb hd using (fun t : Letter.Pattern A =>
    h _ (layout F t.1 hp hu) (fun i => t.2 (t.1.equivFin.symm i)))
  exact ⟨L,hL,B,fun t => (hb t).le,hd⟩

omit [Fintype A]

theorem alphabet_point (U : A → Local F u) (t : Letter.Pattern A) :
    alphabet hA hp hu η (fun a => point η (U a)) t =
      point η ((layout F t.1 hp hu).assemble (fun i => U (t.2 (t.1.equivFin.symm i)))) :=
  Placement.Layout.product_point _ _ _ _ _

theorem observation_point (U : X → A → Local F u) (t : Letter.Pattern A) (x : X) :
    observation hA hp hu η o (fun z a => point η (U z a)) t x =
      Network.Flow.value F.cost F.period_pos (F.put o η.width x) η.width
        ((layout F t.1 hp hu).assemble (fun i => U x (t.2 (t.1.equivFin.symm i)))).val := by
  rw [observation,alphabet_point,read_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
