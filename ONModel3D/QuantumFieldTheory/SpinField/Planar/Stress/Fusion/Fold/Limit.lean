module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Limit.Map

/-!
# Empty-stack readings and their continuum limits

The outside points are assigned independently to the two replicas.
At the initial stack the copies are independent, so each summand is a
product of two ordinary charged moments at distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


abbrev Words := List (Point 2) → List (Point 2) → ℝ

/-- A charge reading with the exterior split between replicas. -/
def value (G : Words) (A B P N : List (Point 2)) : ℝ :=
  blend G A B [] [] P N

theorem tags_sublist {α : Type} (p : List α) (b : Bool) (σ : Fin p.length → Bool) :
    (tags b (assign p σ)).Sublist p := by
  have h := (List.filter_sublist (l := assign p σ) (p := fun a => a.1 == b)).map Prod.snd
  rw [Replica.Probe.assign_snd] at h
  exact h

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N : List (Point 2)} {x : ℕ → Point 2 → Site}

theorem limit (h : Channel ν z K Δ c)
    (hs : ((A ++ P) ++ (B ++ N)).Nodup)
    (hx : ∀ y, Tendsto (fun n => point n (x n y)) atTop (𝓝 y)) :
    Tendsto (fun n => blend (Cloud.site ν z n) (A.map (x n)) (B.map (x n)) [] []
        (P.map (x n)) (N.map (x n))) atTop (𝓝 (value (reading K c) A B P N)) := by
  have he (n : ℕ) :
      blend (Cloud.site ν z n) (A.map (x n)) (B.map (x n)) [] []
        (P.map (x n)) (N.map (x n)) =
      blend (fun p q => Cloud.site ν z n (p.map (x n)) (q.map (x n))) A B [] [] P N :=
    Odd.blend_map _ _ A B [] [] P N
  simp_rw [he]
  simp only [value, blend, List.nil_append]
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  have hs' (b : Bool) : ((A ++ tags b (assign P σ)) ++ (B ++ tags b (assign N τ))).Nodup :=
    List.Sublist.nodup (List.Sublist.append ((List.Sublist.refl A).append (tags_sublist _ b σ))
      ((List.Sublist.refl B).append (tags_sublist _ b τ))) hs
  have hv : (tags false (assign P σ) ++ tags false (assign N τ)).Nodup :=
    (List.Sublist.append (List.sublist_append_right _ _) (List.sublist_append_right _ _)).nodup
      (hs' false)
  exact (h.site_limit (hs' true) hx).mul (h.site_limit hv hx)

theorem single_empty (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ) (P N : List Site) (p : Site) :
    singleAt Stack.empty ν z k Γ R P N p =
      blend (Cloud.site ν z k) [p] [] [] [] P N / normalAt Γ R N.length := by
  simp only [singleAt, Odd.foldedAt, Odd.avg, Stack.read_empty hν, Terminal.tags_append, blend]
  rfl

theorem triple_empty (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (k : ℕ) (Γ : Gauge) (R : ℝ) (P N : List Site) (u : ℝ) (p q v : Site) :
    tripleAt Stack.empty ν z k Γ R P N u p q v =
      blend (Cloud.site ν z k) [p, q] [v] [] [] P N / normalAt Γ R N.length / Γ.rate u := by
  simp only [tripleAt, Odd.foldedAt, Odd.avg, Stack.read_empty hν, Terminal.tags_append, blend]
  rfl

theorem triple_limit (h : Channel ν z K Δ c) {p q v : Point 2}
    (hs : (([p, q] ++ P) ++ ([v] ++ N)).Nodup) (R u : ℝ) :
    Tendsto (fun k => tripleAt Stack.empty ν z k (homogeneous Δ) R
      (P.map (index k)) (N.map (index k)) u (index k p) (index k q) (index k v)) atTop
      (𝓝 (value (reading K c) [p, q] [v] P N / factor Δ R ^ N.length / factor Δ u)) := by
  refine ((limit h hs representative_limit).div_const (factor Δ R ^ N.length) |>.div_const
    (factor Δ u)).congr fun k => ?_
  rw [triple_empty h.regular.free, List.length_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
