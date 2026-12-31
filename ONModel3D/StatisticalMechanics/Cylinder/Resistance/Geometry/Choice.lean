module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Adj
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import Mathlib.Tactic

/-! The shell maximizing its least diagonal entry, with ties resolved
by the least radius. Neither the radius nor the representative uses a
threshold, so the same choice serves all the tail events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open MeasureTheory Finset
open PhaseDiagram.Decay.Radial (rad mem_box_iff natAbs_le_rad rad_le_iff)

variable {H n : ℕ} {u : Site} {x : Site → ℝ}

theorem mem_shell (hn : 0 < n) : u ∈ shell n ↔ rad u = n := by
  rw [shell,mem_sdiff,mem_box_iff,mem_box_iff]
  omega

theorem axis_mem (hn : 0 < n) : Pi.single 0 (n:ℤ) ∈ shell n := by
  rw [mem_shell hn]
  apply le_antisymm
  · refine rad_le_iff.mpr fun j => ?_
    simp only [Pi.single_apply]
    split <;> simp
  simpa using natAbs_le_rad (Pi.single 0 (n:ℤ)) 0

def score (x : Site → ℝ) (n : ℕ) := ⨅ u : ↥(shell n), x u.val

theorem score_le (x : Site → ℝ) (hu : u ∈ shell n) : score x n ≤ x u :=
  ciInf_le (Set.finite_range (fun v : ↥(shell n) => x v.val)).bddBelow ⟨u,hu⟩

theorem le_score {a : ℝ} (hn : 0 < n) (h : ∀ u ∈ shell n, a ≤ x u) :
    a ≤ score x n := by
  have : Nonempty ↥(shell n) := ⟨_,axis_mem hn⟩
  exact le_ciInf fun u => h _ u.property

theorem best (H : ℕ) (x : Site → ℝ) :
    ∃ n ∈ Icc H (2*H), ∀ m ∈ Icc H (2*H), score x m ≤ score x n :=
  exists_max_image _ _ ⟨H,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

open Classical in
def radius (H : ℕ) (x : Site → ℝ) : ℕ := Nat.find (best H x)

def rep (H : ℕ) (x : Site → ℝ) : Site := Pi.single 0 (radius H x : ℤ)

theorem radius_mem (H : ℕ) (x : Site → ℝ) : radius H x ∈ Icc H (2*H) := by
  classical
  exact (Nat.find_spec (best H x)).1

theorem score_le_best (x : Site → ℝ) (hn : n ∈ Icc H (2*H)) :
    score x n ≤ score x (radius H x) := by
  classical
  exact (Nat.find_spec (best H x)).2 n hn

theorem rep_mem (hH : 0 < H) : rep H x ∈ shell (radius H x) :=
  axis_mem (hH.trans_le (mem_Icc.mp (radius_mem H x)).1)

variable {Ω I : Type} [MeasurableSpace Ω] [AddCommGroup I] {X : Ω → Site → ℝ}

theorem measurable_radius (H : ℕ) (hX : ∀ u, Measurable fun ω => X ω u) :
    Measurable (fun ω => radius H (X ω)) := by
  classical
  have hs (n : ℕ) : Measurable (fun ω => score (X ω) n) :=
    Measurable.iInf fun u => hX u.val
  refine measurable_find (fun ω => best H (X ω)) ?_
  intro n
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun m =>
    (MeasurableSet.const _).imp (measurableSet_le (hs m) (hs n)))

theorem measurable_rep (H : ℕ) (hX : ∀ u, Measurable fun ω => X ω u)
    (p : Site →+ I) (i j : I) :
    MeasurableSet {ω | i + p (rep H (X ω)) = j} :=
  measurable_radius H hX (t := {n | i + p (Pi.single 0 (n:ℤ)) = j}) .of_discrete

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
