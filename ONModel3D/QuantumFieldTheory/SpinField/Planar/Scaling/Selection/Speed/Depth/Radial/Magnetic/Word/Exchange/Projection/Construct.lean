module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble the physical projection at a single isolated site. Normalize both arms only after projecting them through the identical finite experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox ring thickness)
open Expense (Position StateSpace)
open Layout (budget outer inner)
open Wedge (tolerance Matches)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m g j d t H k : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p u x : Site}
    {P : Kernel (StateSpace A m j) I} {V : Kernel (StateSpace A m j) J}
    {Q : Model (StateSpace A m j)}
    {r s δ η M B E τ : ℝ}
local notation "S" => box (extentBox m j)
local notation "B₀" => budget m 1
local notation "R" => (t,ring u H)
local notation "O" => (Layout.outer m j d p : Set Site)
local notation "D" => (Layout.inner m j d p : Set Site)

open Expense (Forecast)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
variable {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {L : ℕ} {σ α ε Z G ξ : ℝ} {z : Position m j d p}
    {f : Fin 2 → I → Direction} {b : Fin 2 → Expense.Report A m j d p → Direction}
    {c : Direction}
local notation "Y" => z.read hc

variable {a₀ : Group3 → Equiv.Perm J}
    {F : Fin 2 → J → Direction} {w : Expense.Price ν m ε}
    {b₀ R₀ H₀ D₀ : ℝ} {u₀ u₁ : Direction}

structure Factor (ν : State) (q : Bounds k) (L d j : ℕ) (ε Z D₀ H₀ : ℝ)
    (u : Direction) : Prop where
  raw : testNorm k q.r u * Z ≤ q.M
  scaled : testNorm k q.r u * Wedge.scale ν L d j ε ≤ q.B
  transfer : testNorm k q.r u * exp (-D₀*j) ≤ q.η
  cost : testNorm k q.r u * Wedge.unit ν L d ≤ H₀

variable {q : Bounds k}

set_option maxHeartbeats 1400000 in
theorem construct (ha : Wedge.Projection w hc β j k L q.r D₀ Z b₀ σ Q)
    (hd : exp (b₀*j) ≤ d)
    (hp : Expense.Input hc β j p P e) (hv : Expense.Input hc β j p V a₀)
    (hf : Expense.Colored e k f) (hg : Expense.Colored a₀ k F)
    (hz : 0 ≤ Z) (hb : ∀ i z, testNorm k q.r (f i z) ≤ Z)
    (hb' : ∀ i z, testNorm k q.r (F i z) ≤ Z)
    (ht : P.Uses O) (ht' : V.Uses O)
    (h₁ : Factor ν q L d j ε Z D₀ H₀ u₀) (h₂ : Factor ν q L d j ε Z D₀ H₀ u₁)
    (he : exp (-σ*j)*H₀^2 ≤ q.E) (z : Position m j d p) (i : Fin 2) :
    ∃ v v' : Expense.Report A m j d p → Direction,
      Pair Q (z.read hc) O k q.r q.s q.M q.B q.η q.E
        (report P (Axis.scaled (f i) u₀)) (report V (Axis.scaled (F i) u₁)) v v' := by
  obtain ⟨g,g',hu,hv',hs⟩ := ha z hd hp hv hf hg hb hb'
  have hG : 0 ≤ Wedge.scale ν L d j ε := by
    rw [Wedge.scale,mul_div_assoc]
    exact mul_nonneg (exp_pos _).le (Wedge.unit_pos w.growth _ _).le
  exact ⟨_,_,arm hu (exp_pos _).le ht hz hG hb q.small q.order
    h₁.raw h₁.scaled q.room h₁.transfer q.self i,
    arm hv' (exp_pos _).le ht' hz hG hb' q.small q.order
      h₂.raw h₂.scaled q.room h₂.transfer q.self i,
    (scaled_area h₁.cost h₂.cost (Wedge.unit_pos w.growth _ _).le
      (exp_pos _).le (hs i)).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
