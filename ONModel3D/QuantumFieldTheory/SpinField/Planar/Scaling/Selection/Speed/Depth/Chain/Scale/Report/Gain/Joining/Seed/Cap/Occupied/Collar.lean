module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pairing
import Mathlib.Tactic.Positivity

/-! One seam cluster may occupy different sites on its two sides.
The count and norm enter the backward estimate separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Spherical.Pressure (Schedule Prefix Domain Micro Tuned)
open Real (exp)
open Critical
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type} [Fintype I]
    {a : Schedule} {p : Prefix a} {m n N R K : ℕ} {X H u C Z A : ℝ}
    {b : Domain V N a.r p.C a.L} {y : ∀ i, V i} {x : F}
    {G : Observation.Grid m I} {Q : FieldLaw 2} {f : Micro F b.tower G Q}
    {P U : Portion (b.layer 0)} {φ : Pair (b.layer 0)}


structure Cluster (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Spherical.Pressure.Layer V) where
  left : Portion g
  right : Portion g
  read : Pair g
  extra : ℕ
  price : ℝ

namespace Cluster

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Spherical.Pressure.Layer W}

def value (c : Cluster W g) (v : W) :=
  c.read (partition g v c.left) (partition g v c.right)

def charge (c : Cluster W g) := c.price * exp c.extra

def Fits (c : Cluster (V 0) (b.layer 0)) (s : Path b y K u H A) (n : ℕ) :=
  0 ≤ c.price ∧ c.left.roots.card ≤ n + c.extra ∧ c.right.roots.card ≤ n + c.extra ∧
    s.fitting 0 c.left c.right c.read c.price

variable {s : Path b y K u H A} {c : Cluster (V 0) (b.layer 0)}

theorem Fits.retained (hc : c.Fits s n) (hH : 0 ≤ H) (hx : ‖y N‖ ≤ a.r+a.r) :
    Retained (scalar b.tower y) K N u (terminal H A) 0 (n+c.extra) c.price
      (c.value (y 0)) :=
  s.retained hH hx (Nat.zero_le N) hc.2.2.2 hc.2.1 hc.2.2.1 hc.1

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Different initial clusters use the identical physical pressure.
Summing their weighted charge costs the exponential of the collar size. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Spherical.Pressure (Schedule Prefix Domain Micro Tuned)
open Real (exp)
open Critical
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type} [Fintype I]
    {a : Schedule} {p : Prefix a} {m n N R K : ℕ} {X H u C Z A : ℝ}
    {b : Domain V N a.r p.C a.L} {y : ∀ i, V i} {x : F}
    {G : Observation.Grid m I} {Q : FieldLaw 2} {f : Micro F b.tower G Q}
    {P U : Portion (b.layer 0)} {φ : Pair (b.layer 0)}


variable {J : Type} {S : Finset J} {c : J → Cluster (V 0) (b.layer 0)} {M : ℝ}

set_option maxHeartbeats 1000000 in
def Path.collar (s : Path b y K u H A) (h : Tuned f x y)
    (hz : G.polynomial Q (f.read x) = Z) (hH : 0 < H)
    (hu : 0 ≤ u) (hk : 8*K*u ≤ 1) (hn : (n:ℝ) ≤ C*Energy.volume R)
    (hM : 0 < M) (ht : terminal H A*M ≤ exp (C*Energy.volume R))
    (hc : ∀ i ∈ S, (c i).Fits s n)
    (hprice : (∑ i ∈ S, (c i).charge) ≤ M)
    (he : (X:ℂ) = ∑ i ∈ S, (c i).value (y 0)) :
    Cap.Pairing Z X C R := by
  have hx := (h.bound N le_rfl).1.trans (le_add_of_nonneg_right p.radius.le)
  have hp : 0 < terminal H A := by unfold terminal; positivity
  refine Pairing.of_tuned h hz (mul_pos hp hM) hu hk hn ht
    ⟨J,S,fun i => (c i).extra,fun i => (c i).price,fun i => (c i).value (y 0),
      terminal H A,hp.le,fun i hi => (hc i hi).1,?_,
      fun i hi => (hc i hi).retained hH.le hx,he⟩
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hprice hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
