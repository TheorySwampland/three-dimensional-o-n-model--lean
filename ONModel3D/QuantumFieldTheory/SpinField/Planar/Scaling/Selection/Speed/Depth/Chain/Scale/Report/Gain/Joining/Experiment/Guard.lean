module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Singleton

/-! The initialization and the later mixed screens both use ordinary
word and private atom pairs. No changed rate is needed at initialization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter Reference Carrier
open Growth.Private (Frame Guarded)
open Joining.Projection (costAt)
open Passage.Cover (selected)
open History (Stage Disclosure atIndex before_iff grade_eq)
open Balance.Phase (address lift)
open Recovery.Letter (Word)
open scoped Classical

variable {B D U : Type} [Fintype B] [Fintype U] {m r j R L₀ : ℕ}
    {e : Growth.Experiment B m} {b : U → B} {s : List (Stage (Word D r × U))}
    {ι : Type} {l : Filter ι} {E₀ : ι → Growth.Experiment B m}
    {v : ∀ z, Frame (E₀ z) D U r} {d E : ℝ}

variable {a : ∀ z, Frame (E₀ z) B U m}
    {o : ∀ z, Frame (E₀ z) (Word B m) U 0}
    {w : List (Stage (Word B m × U))}

theorem follow (j : ℕ) (h : Disclosure (b ∘ Prod.snd) w) (hl : 4 ≤ L₀)
    (hs : Passage.Cover.Screen l a w L₀ d E) (ht : Last l a b L₀ d E) :
    Guarded l a b w j L₀ d E :=
  guarded j h hl (fun u hu S i n hn hL => hs u hu S i 0 n (Nat.zero_le _) hn hL) ht

def firstCell (a : Frame e (Word B m) U 0) (z : Site) (x : e.State) : Word B m × U :=
  Prod.map History.single id (a.cell z x)

def front (a : Frame e (Word B m) U 0) (u : Stage (Word B m × U)) (S : Finset Site) :
    Ports e.State where
  all z x y := firstCell a z x = firstCell a z y
  visible z x y := selected u S z (firstCell a z x) (firstCell a z y)
  kept z x y := selected u S z (firstCell a z x) (firstCell a z y)

def Initial (l : Filter ι) (o : ∀ z, Frame (E₀ z) (Word B m) U 0)
    (w : List (Stage (Word B m × U))) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ a ∈ w, ∀ S i n, 4 ≤ n → L₀ ≤ n →
    ∀ᶠ z in l, Deep (E₀ z).mass (front (o z) a S) i 0 n (costAt d E n)

theorem first (j : ℕ) (h : Disclosure (b ∘ Prod.snd) w) (hl : 4 ≤ L₀)
    (hs : Initial l o w L₀ d E) (ht : Last l o b L₀ d E) :
    Guarded l o b (History.initial w) j L₀ d E := by
  refine guarded j h.initial hl ?_ ht
  intro u hu S i n hn hL
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  filter_upwards [hs a ha S i n hn hL] with z hz
  refine hz.project (π := id) (fun _ => rfl) ?_
  refine ⟨?_,fun _ _ _ => id,fun _ _ _ => id⟩
  intro q x y he
  exact Prod.ext (History.single_injective (congrArg Prod.fst he))
    (show (firstCell (o z) q x).2 = (firstCell (o z) q y).2 from congrArg Prod.snd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
