module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Actual
import Mathlib.Tactic.Linarith

/-! Recover the precise exponential pressure factor from the real
occupied layer. This is computed on the full gas, including deleted
rows, before the doubled transfer. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure Spherical.Pressure.Space
open Spherical.Projection (Canvas)
open Real (exp)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}
    {b : Space.Label v p s E P} {z : ↥(c.space ℂ G)} {u θ : ℝ} {j K : ℕ}

local notation "α" => Space.scalar c a z
local notation "β" => D*(5*R)

theorem pressure (v : Space.Vacuum g c a ι d N D)
    (p : Space.Vacuum.Parameters (g := g) N D R C L) (x : V) (hx : ‖ι x‖ ≤ 5*R) :
    g.G.partition (Space.scalar c a (ι x)) g.S =
      (exp (g.count * g.pressure (v.field p).a x) : ℂ) := by
  let A := Space.scalar c a (ι x)
  let f := (v.field p).a x
  have hl : Local g.G g.S id N d (β) A := (v.field p).small _ hx
  have he : A = fun i => (f i : ℂ) := v.restrict x
  have hu := hl.reserve.small
  rw [he] at hu
  have hp : g.G.Small f (fee id d (fun i => (f i:ℂ))) g.S :=
    hu.mono fun i _ => by simp
  have hn : (g.count:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.positive.ne'
  change g.G.partition A g.S = (exp (g.count * (g.G.pressure f g.S / g.count)) : ℂ)
  rw [he,Logarithm.cast_partition,mul_div_cancel₀ _ hn,Gas.pressure,Real.exp_log hp.positive]

theorem ray (v : Space.Vacuum g c a ι d N D)
    (p : Space.Vacuum.Parameters (g := g) N D R C L)
    (x : V) (ht : θ ≤ 1) (hx : ‖x‖ ≤ 5*R*θ) :
    g.G.partition (Space.scalar c a (ι x)) g.S =
      (exp (g.count * g.pressure (v.field p).a x) : ℂ) :=
  pressure v p x ((Cauchy.apply_le ι v.contract _).trans (hx.trans
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) p.radius.le) ht)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! A step of the doubled experiment uses the ordinary pressure
layer. Its two independent occupation sets share the same scalar and
the same decoded parent coefficient. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Layer V} {h : Layer W}
  {R C L u H B : ℝ} {K j n : ℕ} {x : V}
  {c : Layer.Combine g h R C L}

def input (c : Layer.Combine g h R C L) (x : V) := c.scalar.weight (c.scalar.ι x)
def output (c : Layer.Combine g h R C L) (x : V) := c.label (c.scalar.ι x)

structure Step (c : Layer.Combine g h R C L) (x : V) (K j : ℕ) (u : ℝ) where
  stage : Level g.G g.S (input c x) h.H h.S g.X c.J K j u
  pay : g.G.partition (input c x) g.S =
    (exp (g.count * g.pressure c.scalar.a x) : ℂ)
  covers : ∀ i ∈ g.S, ∀ P : Finset g.X, ¬g.H.Apart P i → ¬stage.Q.Apart P (stage.U i)
  result : stage.r.result (output c x) = c.r.result (output c x)

structure Portion (g : Layer V) where
  roots : Finset g.X
  domain : Finset (Finset g.X)
  inside : domain ⊆ g.S
  complete : away g.H g.S roots ⊆ domain

def Portion.all (g : Layer V) (P : Finset g.X) : Portion g :=
  ⟨P,away g.H g.S P,filter_subset ..,Subset.rfl⟩

def partition (g : Layer V) (x : V) (P : Portion g) :=
  g.G.partition (g.graph x) P.domain

abbrev Pair (g : Layer V) := g.A →ₗ[ℂ] g.A →ₗ[ℂ] ℂ

namespace Step

variable (s : Step c x K j u) {P : Portion g}

def fixed (P : Portion g) (e : s.stage.Choice P.roots) :=
  s.stage.fixed P.domain (g.graph x) (output c x) e

def next (P : Portion g) (e : s.stage.Choice P.roots) :=
  s.fixed P e * h.G.partition (c.r.result (output c x)) (away h.H h.S e.occupied)

theorem next_eq (e : s.stage.Choice P.roots) :
    s.stage.output P.domain (g.graph x) (output c x) e = s.next P e := by
  rw [Level.output,s.result]
  rfl

theorem missed (i : Finset g.X) (hi : i ∈ g.S) (hm : i ∉ P.domain) :
    ¬s.stage.Q.Apart P.roots (s.stage.U i) :=
  s.covers i hi P.roots (fun ha => hm (P.complete (mem_filter.mpr ⟨hi,ha⟩)))

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Construct both occupation rounds from the pressure decoder on
the actual real orbit, at each preterminal scale. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure Spherical.Pressure.Space
open Spherical.Projection (Canvas)
open Real (exp)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}
    {b : Space.Label v p s E P} {z : ↥(c.space ℂ G)} {u θ : ℝ} {j K : ℕ}

local notation "α" => Space.scalar c a z
local notation "β" => D*(5*R)

variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type} [∀ i, NormedAddCommGroup (G' i)]
    [∀ i, NormedSpace ℂ (G' i)] [∀ i, CompleteSpace (G' i)]

def build (b : Space.Label v p s E P) (t : Contact g.H g.S r s.parent K)
    (o : Space.Decoder d' s P G') (hs : Cauchy.price R (2*(2*B)) ≤ C)
    (hu : 0 ≤ u) (hb : u ≤ 2*B) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    {x : V} (hx : ‖x‖ ≤ 5*R*θ) (hj : B*θ ≤ share j u) :
    Step (b.combine o t.tracks hs) x K j u where
  stage := level (g := g) (h := h) (z := ι x) (P := P) b t hu hb ht ((Cauchy.apply_le ι v.contract x).trans hx) hj
  pay := ray v p x ht.2 hx
  covers := by
    intro i _ D h hi
    exact h (fun y hy z hz hh => hi y hy z hz (t.extendsBase y z hh))
  result := rfl

def decay (b : Space.Label v p s E P) (t : Contact g.H g.S r s.parent K)
    (o : Space.Decoder d' s P G') (hs : Cauchy.price R (2*(2*B)) ≤ C)
    (hu : 0 ≤ u) (hb : u ≤ 2*B) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    (hθ : B*θ ≤ u/2) {x : V} (hx : ‖x‖ ≤ 5*R*θ*(1/4)^j) :
    Step (b.combine o t.tracks hs) x K j u := by
  have hp : 0 ≤ (1/4:ℝ)^j := pow_nonneg (by norm_num) _
  rw [mul_assoc (5*R)] at hx
  refine build b t o hs hu hb (θ := θ*(1/4)^j) ?_ hx ?_
  · exact ⟨mul_nonneg ht.1 hp,(mul_le_of_le_one_right ht.1
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ht.2⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hθ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
