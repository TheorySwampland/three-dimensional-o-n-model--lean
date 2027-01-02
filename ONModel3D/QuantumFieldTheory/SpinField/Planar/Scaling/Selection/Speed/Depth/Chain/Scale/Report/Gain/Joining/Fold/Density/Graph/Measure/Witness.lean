module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Order

/-! Only mixed words need to be measured spatially. At unused slots the original complete panel gives an exact witness to every requested coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Reconcile
open Meet.Weight (threshold actual start)
open Lag.Ordinary (argument)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Depth (move)
variable [FiniteDimensional ℝ X] {D η μ ε : ℝ} {b : Book κ} {t : F.Tone}
    {V : ℕ → ℕ → List Signal.Mark → X → Direction} {i : ℤ}

open Network.Flow.Mark (Space)
open Reconcile.Dynamic (state dual physical)
open Lag (replace)
open Rebase (probeAt price)
variable {v : Flow.Family} {L : Space Direction →ₗ[Direction] Direction}
    {j' : ℕ} {c δ σ α : ℝ}


open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point)
variable {P : ℕ} {z : Point 2} {O O' : Multiset Flow.Mark.Leg → Prop}
    {L' : Space Direction →ₗ[Direction] Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {A₀ : FormalMultilinearSeries ℝ X X}
local notation "V₀" => Profile.sample T U

def Between (U : ℤ → Expansion ℕ A X) (s j s' j' k : ℕ) (x : X)
    (y : X → Direction) (a : Direction) (δ : ℝ) : Prop :=
  ∃ P : Profile.Panel A,
    (∀ z, ‖z‖ ≤ 1 → testNorm k 1 (y z -
      P.series (Profile.test U s' (-(j':ℤ))) z) ≤ exp (-δ*j')) ∧
    testNorm k 1 (P.series (Profile.test U s (-(j:ℤ))) x - a) ≤ exp (-δ*j')

def Witness (U : ℤ → Expansion ℕ A X) (V : ℕ → ℕ → List Signal.Mark → X → Direction)
    (b : Book κ) (ε : ℝ) (t : F.Tone) (s j : ℕ) (i : ℤ) (j' k : ℕ) (x : X)
    (z : Point 2) (L : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Flow.Mark.Leg → Prop) (P : ℕ) (δ : ℝ) : Prop :=
  ∀ y, Ready ε t j' y →
    let v := (Align.relabel b t i y).map (Limb.shift z)
    Mixed O P v →
    Between U s j (move i s) j' k x (fun d => Contact.probe b V (move i s) j' t d y)
      (L (v.map (token Direction)).prod) δ

theorem unchanged (h : ∀ y z, List.Perm y z → V₀ (move i s) j' y = V₀ (move i s) j' z)
    (ha : ∀ P : Profile.Panel A, Aligned P U s j (move i s) j' k A₀)
    {y : Words t} (hy : Ready ε t j' y) :
    Between U s j (move i s) j' k x (fun d => Contact.probe b V₀ (move i s) j' t d y)
      (Substitution.remaining V₀ (move i s) j' t A₀ x (y.map (Limb.lettersAt b t))) δ := by
  let P := T j' (Contact.marks b t j' y)
  refine ⟨P,fun z _ => ?_,?_⟩
  · let f := P.series (Profile.test U (move i s) (-(j':ℤ))) z
    change testNorm k 1 (f-f) ≤ _
    rw [sub_self,map_zero]
    exact (Real.exp_pos _).le
  change testNorm k 1 (_ - Substitution.remaining _ _ _ _ _ _ (y.map (Absolute.labels b t))) ≤ _
  rw [Substitution.untouched h hy]
  refine le_trans (b := testNorm k 1 (0 : Direction))
    (Substitution.norm_eq (fun d hd => ?_)).le ?_
  · rw [map_sub,map_zero,sub_eq_zero]
    exact ((ha P).series x d hd).symm
  rw [map_zero]
  exact (Real.exp_pos _).le

theorem Witness.comparison
    (h : Witness U V₀ b ε t s j i j' k x z L O P δ)
    (hr : Route F z a L L' O O' P) (he : i = Flow.period F.ratio.val F.period v + a)
    (hp : ∀ y z, List.Perm y z → V₀ (move i s) j' y = V₀ (move i s) j' z)
    (ha : ∀ P : Profile.Panel A, Aligned P U s j (move i s) j' k A₀) :
    let f := Substitution.remaining V₀ (move i s) j' t A₀ x
    let Z := complete L' O' P (unit F v) f
    Comparison U V₀ b ε t s j i j' k x (physical b (scaled Z (unit F v)) t) δ := by
  intro f Z y hy
  change Between U s j (move i s) j' k x _ (physical b (scaled
    (complete L' O' P (unit F v) f) (unit F v)) t y) δ
  rw [completed]
  split
  · rename_i hm
    obtain ⟨h₀,h₁⟩ := hr.passage he hm
    rw [h₁]
    exact h y hy h₀
  exact unchanged hp ha hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
