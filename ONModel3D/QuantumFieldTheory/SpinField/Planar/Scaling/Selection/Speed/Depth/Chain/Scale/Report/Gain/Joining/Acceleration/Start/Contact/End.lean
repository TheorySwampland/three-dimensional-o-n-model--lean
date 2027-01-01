module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk

/-! Contact replacements in the leg's own sphere. The two cases are the point and template terms of the bordered equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

abbrev End (F : Frame κ) := Fin 2 ⊕ Fin F.ends.count

def output (F : Frame κ) (T : Tuning κ) (b : End F) (n : ℕ) (p : Rooted) : Flow.Family :=
  match b with
  | .inl c => F.husk T ((p.1,p.2.1,c),n)
  | .inr i => F.stem T i (p,n)

theorem measurable_output (F : Frame κ) (T : Tuning κ) (b : End F) (n : ℕ) :
    Measurable (output F T b n) := by
  cases b with
  | inl c =>
    exact (F.measurable_husk T).comp ((measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_const)).prodMk measurable_const)
  | inr i => exact (F.measurable_stem T i).comp (measurable_id.prodMk measurable_const)

def endWord (F : Frame κ) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ) : Flow.Family :=
  match b with
  | .inl c => leafAt F T (bottom F.ratio q n) c
  | .inr i => (F.ends.inner i).at F.ends.unit (bottom F.ratio q (n+1))

def segment (F : Frame κ) (T : Tuning κ) (b : End F) (q : Flow.Sphere) (n : ℕ) :=
  Flow.join (Flow.ring (bottom F.ratio q n) n) (endWord F T b q n)

theorem output_eq (h : Margins F T) (b : End F) (n : ℕ) (p : Rooted) :
    output F T b n p = Flow.join p.1 (segment F T b p.2.1 n) := by
  cases b with
  | inl c => exact h.husk_eq ..
  | inr i => simp only [output,Frame.stem,h.core_eq,arm_eq,segment,endWord]

theorem proper (h : Ample F T K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) (ha : (w.2 a).marks = 0) (b : End F) (n : ℕ) :
    Proper F (output F T b n (Flow.root w (w.2 a))) := by
  have hc := hw.root hf ha
  cases b with
  | inl c => exact h.margins.husk_proper hf hc c n
  | inr i => exact h.stem_proper hf hp hc _ i n

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
