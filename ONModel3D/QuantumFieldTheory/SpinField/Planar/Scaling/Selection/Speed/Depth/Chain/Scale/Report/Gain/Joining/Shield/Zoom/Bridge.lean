module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At positive base the horizon already fits in a single coarse step.
At base zero use the walk stored by the request. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical

open Frontier.Letter.Physical
open Frontier.Letter.Physical.Ancestor

open Shield.Lattice (Space Archive Folder size size_pos size_strict size_later directory point
  Scene Query Choice folder ranks span capAt cap_home epoch)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap Issue)
open Layer.Issue (source)

variable {Y : Type} [DecidableEq Y] {m ℓ n d N k b r₀ R v m₀ a : ℕ}
    {α δ β c ε γ : ℝ} {o : Space}
    {L : Experiment.Layout m} {σ : Layer.Sensor L}
    (g : Scene L ℓ N v R o σ) (C : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) {I : Finset (Query L n ℓ N v R o)}
    {D : Archive Y} {V : Finset Y}

local notation "F₀" => folder C (Scene.positive g) (Scene.raised g) mask
local notation "M₀" => Scene.planAt g C mask k d
local notation "G₀" => Scene.mesh g mask
local notation "s₀" => span R (ranks n R) m₀



variable {S : Finset L.Index}
local notation "B₀" => min N (N+1-b)

theorem follow (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀))
    (hn : I.Nonempty) (ht : b = 0 → Near G₀ s₀ I) (hs : Stops g mask S I) :
    ∃ h ≤ 2*I.card, Follows L ℓ N B₀ S h s₀ := by
  by_cases he : b = 0
  · obtain ⟨h,hh,f,hf,hu⟩ := ht he
    rw [he,Nat.sub_zero,min_eq_left (Nat.le_succ _)]
    refine ⟨h,by omega,f,?_,?_⟩
    · intro j hj
      rw [Shield.Lattice.size_self,mul_one]
      exact hf j hj
    intro x hx
    obtain ⟨i,hi,_,hx⟩ := hs x hx
    obtain ⟨j,hj,h₁⟩ := hu i hi
    have h₂ : (G₀).width i ≤ s₀ :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (g.small i.property.1)).trans C.wide
    refine ⟨j,hj,?_⟩
    rw [Shield.Lattice.size_self,mul_one]
    linarith only [h₁,h₂,C.big,hx,dist_triangle (f j) ((G₀).center i) (point L ℓ N x)]
  obtain ⟨i,hi⟩ := hn
  refine ⟨0,Nat.zero_le _,fun _ => (G₀).center i,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro x hx
  obtain ⟨j,hj,_,hx⟩ := hs x hx
  refine ⟨0,le_rfl,?_⟩
  have h₁ := hp.2.2.1 i hi j hj
  rw [ite_eq_right he] at h₁
  change dist ((G₀).center i) ((G₀).center j) + (G₀).width i + (G₀).width j ≤ 2*(R:ℝ)*size m ℓ N B₀ at h₁
  have h₂ := mul_le_mul_of_nonneg_right C.wide (size_pos m ℓ N B₀).le
  change dist ((G₀).center i) (point L ℓ N x) ≤ _
  linarith only [h₁,h₂,hx,dist_triangle ((G₀).center i) ((G₀).center j) (point L ℓ N x),
    (G₀).width_pos i,show 0 ≤ dist ((G₀).center i) ((G₀).center j) from dist_nonneg,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (size_pos m ℓ N B₀).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
