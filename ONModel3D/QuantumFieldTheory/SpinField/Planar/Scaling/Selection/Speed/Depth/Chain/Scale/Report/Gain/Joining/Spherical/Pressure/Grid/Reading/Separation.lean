module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation of the full child regions supplies the margin needed for
independent tests against the unchanged exterior at both prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p D r : ℝ}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000
open Mixed (Graph)

abbrev near (M : Model F) (n : ℕ) {d : ℕ} (i : Finset (Cell d)) :=
  M.Valid Cell.center ((1/(n:ℝ))/2) i

theorem tighter {i : Finset (Cell (n*b))} {g : Graph}
    (hn : 0 < n) (hb : 4 ≤ b) (h : M.Valid Cell.center (1/((n*b:ℕ):ℝ)) i g) :
    near M n i g := by
  refine Model.recenter h fun j hj => ⟨j,hj,?_⟩
  rw [dist_self,zero_add,Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ M.radius_pos.le
  have he : 2 ≤ (b:ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hp : 0 < (b:ℝ) := zero_lt_two.trans_le he
  field_simp
  linarith only [he]

theorem apart {X : Type} {H : Gas X} {u v : Finset (Object X)}
    (h : ¬ (blocks (graph H)).clash u v) :
    H.Apart (unionChild u) (unionChild v) := by
  intro i hi j hj he
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hi
  obtain ⟨t,ht,hy⟩ := mem_biUnion.mp hj
  exact h (.inr fun ha => ha s hs t ht fun _ _ hf => hf i hx j hy he)

theorem gap (hA : 3*M.radius ≤ A)
    {u v : Cluster (n*b)} (h : ¬ (blocks (graph (close n b A ha))).clash u v)
    {i j : Cell (n*b)} (hi : i ∈ unionChild u) (hj : j ∈ unionChild v) :
    2*(M.radius*((1/(n:ℝ))/2)) < dist i.center j.center := by
  have ht : A/(3*n) < dist i.center j.center :=
    lt_of_not_ge (apart h i hi j hj)
  refine lt_of_le_of_lt ?_ ht
  rw [div_mul_eq_div_div]
  have hh : M.radius ≤ A/3 := (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    ((mul_comm M.radius _).le.trans hA)
  exact (show 2*(M.radius*((1/(n:ℝ))/2)) = M.radius/n by ring).le.trans
    (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))

theorem selected_gap (hA : 3*M.radius ≤ A)
    {J : Type} {t : Finset J} {f : J → Cluster (n*b)}
    (h : ∀ i ∈ t, ∀ j ∈ t, (blocks (graph (close n b A ha))).clash (f i) (f j) → i = j) :
    M.Apart Cell.center ((1/(n:ℝ))/2) (fun j : t => unionChild (f j.val)) := by
  intro j k hne i hi l hl
  exact gap hA (fun he => hne (Subtype.ext (h _ j.property _ k.property he))) hi hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
