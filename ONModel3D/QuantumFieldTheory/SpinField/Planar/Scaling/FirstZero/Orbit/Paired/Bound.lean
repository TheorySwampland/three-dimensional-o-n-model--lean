module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Bound.Fresh

/-! A single width works for every draw at the opposite endpoint.
The resulting error is scaled by that endpoint's coefficient norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Return (Tail)
open Cloud (Stage spot)
open Collision.Coupled (Clear pair both useStack value combine_bound draw_bound
  both_left both_right pair_left pair_right)
open Vertical (center)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble BudgetAt Budget Band channel draw)
open Replica.Free (Legs)
open scoped Topology

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Band} {S : Stack}
    {U : Tail} {D : Ensemble} {k d : ℕ} {v w : ℝ × ℝ} {V W : Bool → ℝ × ℝ} {E L : ℝ}

theorem ResultAt.opposite {e : Bool} (h : ResultAt U Q A S D e k d v V E L) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs} {i j : ℕ},
      Clear A a.2 P N → i + j + P.length + N.length ≤ d →
      |draw (spot (center (!e)) a) i j (fun u => value p D ν z e k v a (u ++ P) N) -
        draw (spot (center (!e)) a) i j
          (fun u => channel ν z (useStack p S) e k (V p) a (u ++ P) N)| ≤ E := by
  have hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ A.ρ / 2 :=
    Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (ge_mem_nhds (half_pos A.pos)))
  obtain ⟨c, ⟨hc, hle⟩, hb⟩ := (hs.and (h.bound p)).exists
  have ht := ((Cloud.smooth_spot (center (!e))).mono (cluster_le U)).located c hc
  filter_upwards [hb, ht] with a ha hn P N i j hclear hlen
  refine draw_bound (Cloud.cube_prob ..) fun u hu hm => ?_
  exact ha (hclear.prepend hle fun l hl => (hn _ (hm l hl)).le)
    (by rw [List.length_append, hu]; exact hlen)

theorem ResultAt.left (h : ResultAt U Q A S D false 0 (k+k+2+d) v V E L) (w : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k (V p) w a P N| ≤
        2 * Evolution.size w * E := by
  filter_upwards [h.opposite p] with a ha P N hc hd
  rw [both_left, pair_left]
  exact combine_bound w fun i j hij => ha (i := i) (j := j) hc (by omega)

theorem ResultAt.right (h : ResultAt U Q A S D true k (2+d) w W E L) (v : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k v (W p) a P N| ≤
        2 * Evolution.size v * E := by
  filter_upwards [h.opposite p] with a ha P N hc hd
  rw [both_right, pair_right]
  exact combine_bound v fun i j hij => ha (i := i) (j := j) hc (by omega)

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {U : Tail} {D : Ensemble} {k d : ℕ} {v w : ℝ × ℝ} {V W : Bool → ℝ × ℝ} {E L : ℝ}

theorem Result.opposite {e : Bool} (h : Result U Q A S D e k d v V E L) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs} {i j : ℕ},
      Clear A a.2 P N → i + j + P.length + N.length ≤ d →
      |draw (spot (center (!e)) a) i j (fun u => value p D ν z e k v a (u ++ P) N) -
        draw (spot (center (!e)) a) i j
          (fun u => channel ν z (useStack p S) e k (V p) a (u ++ P) N)| ≤ E :=
  h.general.opposite p

theorem Result.left (h : Result U Q A S D false 0 (k+k+2+d) v V E L) (w : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k (V p) w a P N| ≤
        2 * Evolution.size w * E :=
  h.general.left w p

theorem Result.right (h : Result U Q A S D true k (2+d) w W E L) (v : ℝ × ℝ) (p : Bool) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |both p D ν z k v w a P N - pair ν z (useStack p S) k v (W p) a P N| ≤
        2 * Evolution.size v * E :=
  h.general.right v p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
