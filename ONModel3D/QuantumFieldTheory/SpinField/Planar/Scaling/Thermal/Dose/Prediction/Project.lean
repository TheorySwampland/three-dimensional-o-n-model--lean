module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Exact simultaneous projection of local observations onto walls of
different radii. Inactive observations remain spectators during every
signed projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Finset MeasureTheory NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {I : Type} [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : I → Site}
  {r : I → ℕ} {F : I → Observable} {s : Finset I} {i j : I}

def Clear (z : I → Site) (r : I → ℕ) (s : Finset I) : Prop :=
  ∀ i ∈ s, 0 < r i ∧ ∀ j, i ≠ j →
    4 * (r i : ℝ) + 4 * (r j : ℝ) + 2 < dist (z i) (z j)

omit [DecidableEq I] in
theorem Clear.remote (hz : Clear z r s) (hi : i ∈ s) (hne : i ≠ j)
    {u : Site} (hu : u ∈ box (max 1 (r j))) : z j + u - z i ∉ box (r i - 1) := by
  intro he
  have hb := norm_sub_le (z j + u - z i) u
  rw [show z j + u - z i - u = z j - z i by abel, ← dist_eq_norm, dist_comm] at hb
  have hm := mem_box_norm.mp (Cut.box_subset (show r i - 1 ≤ r i by omega) he)
  have hv := mem_box_norm.mp (Cut.box_subset (show max 1 (r j) ≤ r j + 1 by omega) hu)
  push_cast at hv
  linarith only [hb,hm,hv,(hz i hi).2 j hne,Nat.cast_nonneg (α := ℝ) (r i),
    Nat.cast_nonneg (α := ℝ) (r j)]

def project (r : I → ℕ) (F : I → Observable) (s : Finset I) (i : I) : Observable :=
  if i ∈ s then gibbsAverage (box (r i - 1)) (F i) else F i

theorem bounded (hF : ∀ i, IsBoundedObservable (F i)) (i : I) :
    IsBoundedObservable (project r F s i) := by
  unfold project
  split
  · exact (hF i).gibbsAverage _
  · exact hF i

theorem localize (hs : ∀ i ∈ s, 0 < r i) (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site)) (i : I) :
    DependsOn (project r F s i) (box (max 1 (r i)) : Set Site) := by
  unfold project
  split_ifs with h
  · have hd' := hd i
    rw [max_eq_right (hs i h)] at hd' ⊢
    exact (wall_dependsOn (hs i h) (hF i).1 hd').mono
      (coe_subset.mpr sdiff_subset)
  · exact hd i

variable [Fintype I]

private theorem spectator (hz : Clear z r s) (hi : i ∈ s)
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site)) :
    DependsOn (fun σ => ∏ j ∈ univ.erase i, F j (translate (z j) σ))
      {u | u - z i ∉ box (r i - 1)} := by
  intro σ τ he
  refine prod_congr rfl fun j hj => hd j fun u hu => ?_
  exact he (z j + u) (hz.remote hi (ne_of_mem_erase hj).symm hu)

private theorem rest (z : I → Site) (hF : ∀ i, IsBoundedObservable (F i)) (i : I) :
    IsBoundedObservable (fun σ => ∏ j ∈ univ.erase i, F j (translate (z j) σ)) := by
  choose b hb using fun j => (hF j).2
  exact ⟨measurable_fun_prod _ (fun j _ => ((hF j).translate _).1),
    ∏ j ∈ univ.erase i, b j, fun σ => by
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hb j _⟩

theorem integral_project (hν : IsFreeBoundaryState betaChi ν) (hz : Clear z r s)
    (hF : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (box (max 1 (r i)) : Set Site)) :
    (∫ σ, ∏ i, F i (translate (z i) σ) ∂ν.toMeasure) =
      ∫ σ, ∏ i, project r F s i (translate (z i) σ) ∂ν.toMeasure := by
  induction s using Finset.induction_on with
  | empty => simp [project]
  | @insert i s hi ih =>
    have hh : Clear z r s := fun j hj => hz j (mem_insert_of_mem hj)
    have hi' := mem_insert_self i s
    have hr := fun j hj => (hh j hj).1
    have hs := spectator hz hi' (localize hr hF hd)
    have he := integral_wall_mul hν (z i) (bounded (s := s) (r := r) hF i)
      (rest z (bounded (s := s) (r := r) hF) i) hs
    have hx : project r F s i = F i := ite_eq_right hi
    have hw (σ) :
        (∏ j ∈ univ.erase i, project r F (insert i s) j (translate (z j) σ)) =
        ∏ j ∈ univ.erase i, project r F s j (translate (z j) σ) :=
      prod_congr rfl fun j hj => by simp [project,ne_of_mem_erase hj]
    rw [ih hh]
    simp_rw [← mul_prod_erase _ _ (mem_univ i),hw,
      show project r F (insert i s) i = gibbsAverage (box (r i - 1)) (F i)
        from ite_eq_left hi',← hx]
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
