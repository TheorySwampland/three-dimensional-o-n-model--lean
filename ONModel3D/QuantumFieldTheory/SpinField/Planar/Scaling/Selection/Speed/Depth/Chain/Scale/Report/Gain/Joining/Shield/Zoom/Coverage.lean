module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical request pays for all integral ancestors through a
common level covering its diameter and the entire priced cell. -/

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

def cost (n m R m₀ d : ℕ) : ℝ :=
  (factor n m R m₀ d:ℝ) + (6+6144*span R (ranks n R) m₀)*packingFee (span R (ranks n R) m₀) + 1

theorem cost_pos (n m R m₀ d : ℕ) : 0 < cost n m R m₀ d := by
  unfold cost Shield.Lattice.span
  positivity

theorem goal_bound (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀)) (hn : I.Nonempty) :
    (goal v R b:ℝ) ≤ 6144*s₀*I.card := by
  unfold goal
  by_cases he : b = 0
  · rw [ite_eq_left he,Nat.cast_mul]
    norm_num
    linarith only [hp.2.2.2 he]
  rw [ite_eq_right he,Nat.cast_mul]
  norm_num
  have hu := le_mul_of_one_le_right (zero_le_one.trans C.big)
    (Nat.one_le_cast (α := ℝ) |>.mpr (card_pos.mpr hn))
  linarith only [C.wide,hu,C.big]

local notation "D₀" => ledger g C mask k d

variable {M : Frontier.Layout (Query L n ℓ N v R o)} {hr : r₀ ≤ R} {ho : g.Order mask M}
    {E : Epoch L (g.dossier d mask) M N k d}
    {ha : (I : Set (Query L n ℓ N v R o)).Pairwise M.apart}


set_option maxHeartbeats 1900000 in
theorem coverage (hk : k ≤ N) (hx : Cut.Request D₀ a c ε I γ) :
    ∃ l, k+2 ≤ l ∧ Cluster L ℓ N ((frames (g.room d ho hr) E).slice I ha).bottom l ∧
      ((names L ℓ l ((frames (g.room d ho hr) E).slice I ha).bottom).card:ℝ)+1 ≤ cost n m R m₀ d * I.card := by
  obtain ⟨b,hb,hp,ht⟩ := packed g C mask hx
  have hs : Stops g mask ((frames (g.room d ho hr) E).slice I ha).bottom I := stops (ho := ho) (E := E) (hr := hr) (ha := ha) g mask
  obtain ⟨q,hq,hc,_⟩ := group g C mask hp hs
  obtain ⟨h,hh,hw⟩ := follow g C mask hp hx.nonempty ht hs
  refine ⟨(min N (N+1-b))+(q+2),by omega,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact (hc.levels x hx).trans (by omega)
  · intro x hx y hy
    exact (hc.diameter x hx y hy).trans ((size_strict g.positive).monotone (by omega))
  have h₁ : (names L ℓ (min N (N+1-b)) ((frames (g.room d ho hr) E).slice I ha).bottom).card ≤ factor n m R m₀ d * I.card :=
    integer_bound (ho := ho) (E := E) (hr := hr) (ha := ha) g C mask hp
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr hq).trans (goal_bound g C mask hp hx.nonempty)
  have h₃ : (h:ℝ) ≤ 2*I.card := by exact_mod_cast hh
  have h₄ : 1 ≤ (I.card:ℝ) := Nat.one_le_cast.mpr (card_pos.mpr hx.nonempty)
  have h₅ : ((2*h+(q+2):ℕ):ℝ) ≤ (6+6144*s₀)*I.card := by
    push_cast
    linarith only [h₂,h₃,h₄]
  refine (add_le_add (Nat.cast_le (α := ℝ) |>.mpr
    (lift_count g.positive (zero_lt_one.trans_le C.big) hw (q+2))) le_rfl).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  have h₆ : ((names L ℓ (min N (N+1-b)) ((frames (g.room d ho hr) E).slice I ha).bottom).card:ℝ) ≤ (factor n m R m₀ d:ℝ)*I.card := by exact_mod_cast h₁
  unfold cost
  linarith only [h₆,h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (packingFee s₀))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
