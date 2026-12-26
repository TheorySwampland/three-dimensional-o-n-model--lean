module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room

/-! At a fixed small width, all positive legs drawn at the opposite
endpoint remain separated from the negative legs in the band. A
single event thus controls every allocation at that endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter
open Cloud (Stage cluster cluster_le spot)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble Budget Band Fresh channel draw draw_error)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose Legs)
open Vertical (center)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {D : Ensemble} {e : Bool} {k d : ℕ} {v : ℝ × ℝ} {V : Bool → ℝ × ℝ} {E L : ℝ}

theorem Clear.prepend {n : ℕ} {P N U : Legs} {c : ℝ} (h : Clear A n P N) (hc : c ≤ A.ρ / 2)
    (hu : ∀ l ∈ U, dist (point n l.2) (center (!e)) ≤ c) : Fresh A e c n (U ++ P) N where
  left l hl := (List.mem_append.mp hl).elim (fun hi => .inr (hu l hi)) (fun hi => .inl (h.left l hi))
  right := h.right
  plain i hi j hj he := by
    rcases List.mem_append.mp hi with hi | hi
    · refine le_trans ?_ (Evolution.le_dist_of_near (hu i hi) (A.time _ (h.right j hj)))
      linarith only [hc, A.pos]
    exact h.plain i hi j hj he

private theorem draw_bound {x : Dose} {i j : ℕ} {f g : Legs → ℝ}
    (hx : Cloud.Prob x) (h : ∀ u : Legs, u.length = i+j → (∀ l ∈ u, l.2 ∈ x.support) →
      |f u - g u| ≤ E) : |draw x i j f - draw x i j g| ≤ E := by
  simpa only [zero_mul, add_zero] using
    (draw_error (f := f) (g := g) (i := i) (j := j) (t := 0) (k := fun _ => 0) (ε := E)
      hx fun u hu hl => by simpa only [zero_mul, add_zero] using h u hu hl)

theorem Result.opposite (h : Result Q A S D e k d v V E L) (p : Bool) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs} {i j : ℕ},
      Clear A a.2 P N → i + j + P.length + N.length ≤ d →
      |draw (spot (center (!e)) a) i j (fun u => value p D ν z e k v a (u ++ P) N) -
        draw (spot (center (!e)) a) i j
          (fun u => channel ν z (useStack p S) e k (V p) a (u ++ P) N)| ≤ E := by
  have hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ A.ρ / 2 :=
    Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (ge_mem_nhds (half_pos A.pos)))
  obtain ⟨c, ⟨hc, hle⟩, hb⟩ := (hs.and (h.bound p)).exists
  have ht := ((Cloud.smooth_spot (center (!e))).mono cluster_le).located c hc
  filter_upwards [hb, ht] with a ha hn P N i j hclear hlen
  refine draw_bound (Cloud.cube_prob ..) fun u hu hm => ?_
  exact ha (hclear.prepend hle fun l hl => (hn _ (hm l hl)).le)
    (by rw [List.length_append, hu]; exact hlen)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
