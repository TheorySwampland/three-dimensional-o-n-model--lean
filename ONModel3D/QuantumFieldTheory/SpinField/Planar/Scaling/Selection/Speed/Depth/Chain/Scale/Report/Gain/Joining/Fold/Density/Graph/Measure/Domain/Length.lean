module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Retain the physical index of every translated mark. A short initial depth for the label size gives the one-third lower bound in the larger common box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_natCast)

def Large (m J d : ℕ) : Prop :=
  ∃ x : ℝ, (width m:ℝ)^(-(J:ℝ)/3) ≤ x ∧ d = ⌊(width m:ℝ)^J*x⌋₊

theorem longer (hb : 1 < β) (hj : 15*j ≤ 16*j') {x : ℝ}
    (hx : β^(-((j/16:ℕ):ℝ)/3) ≤ x) :
    Large m (4*j/3) ⌊β^j'*x⌋₊ := by
  let D := 4*j/3
  have ha : (15:ℝ)*j ≤ 16*j' := by exact_mod_cast hj
  have hl : 16*((j/16:ℕ):ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 16*(j/16) ≤ j by omega)
  have hu : 3*(D:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast (show 3*D ≤ 4*j by unfold D; omega)
  have hp := zero_lt_one.trans hb
  refine ⟨β^j'*x/β^D,?_,?_⟩
  · rw [le_div_iff₀ (pow_pos hp _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (pow_pos hp _).le)
    rw [← rpow_natCast,← rpow_natCast,← rpow_add hp,← rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hb.le
    change -(D:ℝ)/3 + D ≤ _
    linarith only [ha,hl,hu,Nat.cast_nonneg (α:=ℝ) j]
  rw [mul_div_cancel₀ _ (pow_pos hp D).ne']

def index (v : List Signal.Mark) (y : Site) :
    Index v ≃ Index (v.map (Reconcile.Shift.move y)) :=
  (finCongr (List.length_map _)).symm

theorem get (v : List Signal.Mark) (y : Site) (i : Index v) :
    (v.map (Reconcile.Shift.move y)).get (index v y i) =
      Reconcile.Shift.move y (v.get i) := by
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem labels (hm : F.period = β) (hb : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j : ℕ, Meet.Weight.start C (F.size t) ≤ j/16 →
    ∀ j' : ℕ, 15*j ≤ 16*j' → ∀ u, Ready ε t j' u → ∀ (v : List Signal.Mark) (y : Site),
    Position K g j' ρ (marks b t j' u) (v.map (Reconcile.Shift.move y)) →
    ∀ i : Index v, Large m (4*j/3) (v.get i).2.1 := by
  obtain ⟨C,hC,h⟩ := Short.sizes b.unit hb F
  refine ⟨C,hC,fun t j hj j' hlow u hu v y hv i => ?_⟩
  have he : List.Forall₂ Align.Nearby (marks b t j' u) (v.map (Reconcile.Shift.move y)) :=
    hv.near
  let a := Target.atom u (Align.order he (index v y i))
  have ha : Allowed a := hu.safe.allowed _ (Target.atom_mem _)
  have hx := (h t _ hj a ha).1
  conv_lhs at hx => rw [hm]
  have hd : (v.get i).2.1 = (point b t j' a).2.1 := by
    have hd := (Align.at_point he hu (index v y i)).size
    rw [get] at hd
    exact hd
  rw [hd,TreeJet.Layout.point_size _ _ ha,Signal.step]
  simp only [hm,div_inv_eq_mul]
  rw [mul_comm _ (β^j')]
  exact longer (F.period_gt.trans_eq hm) hlow hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
