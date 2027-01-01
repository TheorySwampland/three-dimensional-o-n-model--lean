module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Palette
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Defect

/-! The full graph coefficient array is exactly fixed by signed permutations before passage to the exterior quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Signed Group3)
open Mark.Orbit (push)
variable {ρ : Group3 →* Equiv.Perm J} {α : Equiv.Perm J}
    (hk : ∀ (c : J) (w : Child m l → J), probability K (α c) (α ∘ w) = probability K c w)
    (hh : ∀ z, H (α ∘ z) = H z)

open Initial.Orbit (project action)

variable (hU : ∀ j, Initial.Orbit.project ρ (U j) = U j)
    (g₀ : Signed (Fin 2))

omit [Fintype J] in
include hU in
theorem push_entry (j : Index n) (c : J) :
    push g₀⁻¹ (U j c) = U j ((ρ (1,g₀)).symm c) := by
  have h := Initial.Orbit.fixed ρ g₀ (U j)
  rw [hU] at h
  have ht := congrFun h ((ρ (1,g₀)).symm c)
  rwa [Initial.Orbit.action_apply,Equiv.apply_symm_apply] at ht

include hU in
theorem push_panel (C : Layout F q u X.card)
    (f y : (↥X → J) → Jet ℂ n)
    (h : ∀ z, y ((ρ (1,g₀)).symm ∘ z) = f z) (j : Index n) :
    push g₀⁻¹ (panel η hA hq U C f j) = panel η hA hq U C y j := by
  simp only [panel,vector,map_sum,map_smul]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (ρ (1,g₀)).symm) _ _
    fun z => ?_
  refine sum_congr rfl fun i _ => ?_
  simp only [multiply,letter,map_sum,map_smul,Full.push_product,push_entry hU]
  rw [← h z]
  rfl

variable (hs : ∀ (g : Signed (Fin 2)) c (w : Child m l → J),
    probability K ((ρ (1,g)).symm c) ((ρ (1,g)).symm ∘ w) = probability K c w)
    (hH : ∀ (g : Signed (Fin 2)) z, H ((ρ (1,g)).symm ∘ z) = H z)

include hU hs hH in
theorem push_raw (d : ℕ) (i : Site) (c : J) (j : Index n) :
    push g₀⁻¹ (rawAt K l d η hA hq U H i (ρ (1,g₀) c) u j) =
      rawAt K l d η hA hq U H i c u j := by
  unfold rawAt
  split
  · refine push_panel hU g₀ _ _ _ (fun z => ?_) j
    have ht := joint_relabel (α := (ρ (1,g₀)).symm) (hs g₀) (hH g₀) i (ρ (1,g₀) c) z
    rwa [Equiv.symm_apply_apply] at ht
  exact map_zero _

include hU hs hH in
theorem signed_harvest (d : ℕ) :
    Full.Center.average ρ (harvest K l v r U H u d) = harvest K l v r U H u d := by
  funext j
  have he (g : Signed (Fin 2)) :
      action ρ g (harvest K l v r U H u d j) = harvest K l v r U H u d j := by
    funext c
    rw [Initial.Orbit.action_apply]
    simp only [harvest,map_sum,push_raw hU g hs hH]
  rw [Full.Center.average_apply,Initial.Orbit.project_apply]
  simp_rw [he]
  exact Initial.Orbit.mean _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
