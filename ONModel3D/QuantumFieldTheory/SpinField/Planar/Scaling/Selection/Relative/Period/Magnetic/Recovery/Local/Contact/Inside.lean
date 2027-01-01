module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Annulus
import Mathlib.Tactic.Linarith

/-! Sum the inward layers after the opening step. Every finite sum is exactly a truncated integral with the original exterior and no singular point included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)

open Link.Sheet (layer)

def tip (F : Network.Flow.Frame κ) (v : ℝ) := edge F.ratio.val (v/2) 1

theorem tip_pos (F : Network.Flow.Frame κ) (hv : 0 < v) : 0 < tip F v :=
  edge_pos F.ratio.property (half_pos hv) _

theorem tip_lt (F : Network.Flow.Frame κ) (hv : 0 < v) : tip F v < v := by
  have h := monotone (B := F.ratio.val) (one_lt_pow₀ F.period_gt F.long_pos)
    (half_pos hv) (Nat.zero_le 1)
  rw [show edge F.ratio.val (v/2) 0 = v/2 by simp [edge]] at h
  exact h.trans_lt (half_lt_self hv)

theorem edge_tip (F : Network.Flow.Frame κ) (v : ℝ) (j : ℕ) :
    edge F.ratio.val (tip F v) j = edge F.ratio.val (v/2) (1+j) := by
  simp only [tip,edge,pow_add,mul_inv,mul_assoc,mul_left_comm]

theorem shell_tip (F : Network.Flow.Frame κ) (v : ℝ) (j : ℕ) :
    shell F.ratio.val (tip F v) j = shell F.ratio.val (v/2) (1+j) := by
  rw [shell,edge_tip,edge_tip,← Nat.add_assoc]
  rfl

include r h b ho hp in
theorem density_integrable (hv : 0 < v) (hu : v < u) (i : Fin 2)
    (hs : MeasurableSet S) (hy : S ⊆ cube v) {t : ℝ} (ht : 0 < t)
    (hz : ∀ z ∈ S, t < radius z) : IntegrableOn (D.density (attach O i F.ends.unit)) S := by
  have hw : Initial.Place.Valid F (attach O i F.ends.unit) := ho.join h.fit.one (h.centerLeg b i)
  refine r.remote hs (Mark.plain_interior h.fit hw.1 (hp.join (fun _ => rfl))) ?_
  intro j
  change ∃ c > 0, ∀ z ∈ S, c ≤ radius (z - (Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 j).center)
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    refine ⟨u-v,sub_pos.mpr hu,fun z hS => le_trans ?_ (norm_le_radius _)⟩
    rw [norm_sub_rev]
    linarith only [Word.outside_norm ho (hv.trans hu) hp h.fit.one j,mem_cube.mp (hy hS),
      norm_sub_norm_le (O.2 j).center z]
  | right j =>
    rw [Fin.append_right]
    refine ⟨t,ht,fun z hS => ?_⟩
    change t ≤ radius (z-0)
    rw [sub_zero]
    exact (hz z hS).le

include r h b ho hp in
theorem shell_integrable (hv : 0 < v) (hu : v < u) (i : Fin 2) (j : ℕ) :
    IntegrableOn (D.density (attach O i F.ends.unit)) (shell F.ratio.val (v/2) j) := by
  refine density_integrable h b r ho hp hv hu i (measurable_annulus _ _) ?_
    (edge_pos F.ratio.property (half_pos hv) (j+1)) (fun _ hz => hz.1)
  intro z hz
  have he := monotone (B := F.ratio.val) (one_lt_pow₀ F.period_gt F.long_pos)
    (half_pos hv) (Nat.zero_le j)
  have he' : edge F.ratio.val (v/2) 0 = v/2 := by simp [edge]
  rw [he'] at he
  exact mem_cube.mpr ((norm_le_radius z).trans_lt
    (hz.2.trans_lt (he.trans_lt (half_lt_self hv))))

include h b r ho hp in
theorem sum_inside (hv : 0 < v) (hu : v < u) (i : Fin 2) (m : ℕ) :
    (∑ j ∈ Finset.range m, ∫ z in shell F.ratio.val (v/2) (1+j), D.density (attach O i F.ends.unit) z) =
      ∫ z in annulus (tip F v) (edge F.ratio.val (tip F v) m), D.density (attach O i F.ends.unit) z := by
  have hi := accumulated (f := D.density (attach O i F.ends.unit))
    (B := F.ratio.val) (one_lt_pow₀ F.period_gt F.long_pos) (tip_pos F hv)
    (fun j => by rw [shell_tip]; exact shell_integrable h b r ho hp hv hu i _) m
  simp_rw [shell_tip] at hi
  exact hi.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
