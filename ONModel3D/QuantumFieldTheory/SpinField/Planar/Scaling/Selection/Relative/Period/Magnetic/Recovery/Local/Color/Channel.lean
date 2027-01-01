module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Track


/-! Use the physical row probabilities to transport signed invariance through the whole narrow word iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Local.Level (Rows)
open Mark.Orbit (push)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable {p : A → (Fin k → A) → ℝ} (hp : Rows ρ p)
    (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (L : Layout F u u k)
    {a : Spacing} (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q)) (Y : A → Mass F q)

def Coherent (ρ : Group3 →* Equiv.Perm A) (Y : A → Mass F q) : Prop :=
  ∀ (g : Signed (Fin 2)) c, push g (Y ((ρ (1,g)).symm c)) = Y c

omit [Fintype A] in
theorem coherent_iff : Coherent ρ Y ↔ Initial.Orbit.project ρ Y = Y := by
  have he (g : Signed (Fin 2)) :
      Initial.Orbit.action ρ g⁻¹ Y = fun c => push g (Y ((ρ (1,g)).symm c)) := by
    funext c
    rw [Initial.Orbit.action_apply,inv_inv,← Equiv.Perm.inv_def,← map_inv]
    simp
  constructor
  · intro ht
    have hh (g : Signed (Fin 2)) : Initial.Orbit.action ρ g Y = Y := by
      simpa only [inv_inv] using (he g⁻¹).trans (funext (ht g⁻¹))
    rw [Initial.Orbit.project_apply]
    simp_rw [hh]
    exact Initial.Orbit.mean _
  intro ht g c
  rw [← congrFun (he g) c]
  exact congrFun (by rw [← ht,Initial.Orbit.fixed]) c

include hp in
theorem combine
    (G : (Fin k → A) → Mass F u)
    (hg : ∀ (g : Signed (Fin 2)) x, push g (G ((ρ (1,g)).symm ∘ x)) = G x) :
    Coherent ρ (fun c => ∑ t, p c t • G t) := by
  intro g c
  let e := Equiv.arrowCongr (Equiv.refl (Fin k)) (ρ (1,g)).symm
  rw [map_sum,← e.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  change push g (p ((ρ (1,g)).symm c) ((ρ (1,g)).symm ∘ t) • G ((ρ (1,g)).symm ∘ t)) = _
  rw [hp.signed,map_smul,hg]

include hp in
theorem on_layout (L : Layout F q u k) (hy : Coherent ρ Y) :
    Coherent ρ (fun c => ∑ t, p c t • L.product η hA hq (fun i => Y (t i))) := by
  refine combine hp _ (fun g x => ?_)
  rw [Full.push_product]
  exact congrArg _ (funext fun _ => hy g _)

variable {b : ℝ} (hqu : q ≤ u) (hr : Report.Region S.grading u q S.r b)

set_option maxHeartbeats 1200000 in
theorem track_fixed [Nonempty A] (hf : S.weights.Realizes K S.mark S.r)
    (hc : Letter.Packet.Field.Symmetry.Compatible ρ K)
    {X : A → Mass F q} (hx : Coherent ρ X)
    (h₀ : Coherent ρ (widen hqu S.η ∘ X)) (j : ℕ) :
    Coherent ρ (Level.raw S K (widen hqu S.η ∘ X) j) ∧
      Coherent ρ (Level.track S K hqu hr X j) := by
  induction j with
  | zero => exact ⟨h₀,hx⟩
  | succ j ih =>
    have ht : Coherent ρ (widen hqu S.η ∘ Level.track S K hqu hr X j) := by
      rw [Level.track_eq]; exact ih.1
    constructor
    · rw [Level.raw]
      exact on_layout (Level.rows hf hc) S.η S.protect S.region.small
        (Level.raw S K (widen hqu S.η ∘ X) j) (Full.layout S) ih.1
    · rw [Level.track]
      exact on_layout (Level.rows hf hc) S.η S.protect S.region.small
        (widen hqu S.η ∘ Level.track S K hqu hr X j) (Level.narrow S hr) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
