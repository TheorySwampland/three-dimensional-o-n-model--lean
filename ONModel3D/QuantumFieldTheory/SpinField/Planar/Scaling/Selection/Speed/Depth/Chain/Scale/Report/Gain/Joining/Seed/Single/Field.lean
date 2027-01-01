module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Sleeve

/-! Keep the higher private atoms outside the exchange. Every
selected pixel already has its complete letter in the short
record, so patching the selected private table changes nothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

variable (A : Scene.Arena g mask Z 0)

def field (Z : Zone (g.mesh mask).balls) (i : L.Index) : Space :=
  if L.level i = 0 then point L ℓ 0 i else fun j => Z.z j + Z.outer

theorem near (h : L.level i ≤ 0) : field Z i = point L ℓ 0 i :=
  ite_eq_left (Nat.eq_zero_of_le_zero h)

theorem low (hi : Inside Z h (field Z i)) : L.level i ≤ 0 := by
  by_contra hn
  have he : field Z i = fun j => Z.z j + Z.outer := ite_eq_right (fun e => hn e.le)
  have hd := (dist_le_pi_dist Z.z (field Z i) 0).trans_lt hi.1
  rw [he,Real.dist_eq] at hd
  simp only [sub_add_cancel_left,abs_neg] at hd
  exact (le_abs_self _).not_gt hd

def place (b : U → B) :
    Position (station σ b s (g.dossier 1 mask)) Z :=
  A.position _ (fun _ => rfl) (field Z) fun _ hi => near hi

include A in
theorem permitted (hi : Inside Z h (field Z i)) : allowed L ℓ 0 v R o i := by
  have ht := low hi
  rw [near ht] at hi
  have hh : 0 ≤ A.halo :=
    (mul_nonneg (by norm_num) (size_pos ..).le).trans (A.wide le_rfl)
  exact A.query ht (hi.1.le.trans (le_add_of_nonneg_right hh))

variable {x y : L.State B U}

include A in
theorem equal (hv : Visible g J F) (hi : Inside Z h (field Z i))
    (he : F.code x y) : x i = y i := by
  have hl := low hi
  rcases i with p|z
  · exact hv.label p (permitted A hi) _ _ he
  exact (Nat.not_succ_le_zero _ hl).elim

theorem patch (hv : Visible g J F) (he : F.code x y) :
    Raw.Exchange.patch ((place A b).atoms h) x y = x := by
  funext i
  by_cases hi : i ∈ (place A b).atoms h
  · exact (ite_eq_left hi).trans (equal A hv ((place A b).cell_mem.mp hi) he).symm
  exact ite_eq_right hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
