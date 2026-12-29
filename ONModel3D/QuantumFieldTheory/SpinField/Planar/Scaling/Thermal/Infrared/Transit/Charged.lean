module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Four

/-! Pass all finite charged words to one thermal endpoint. No
regularity is imposed at collisions, and site representatives may
move independently on the selected mesh sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation Stress.Fusion
open Collision.Ring (spinUnit factor link Stack)
open Harmonic.Spatial (index point)
open Stress.Fusion.Charge (reading representative_limit)
open Length.Return (Path Active Control)
open Bond (price)
open scoped Topology

variable {ν : Path} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
theorem charged {v : ℕ → ℕ} (hv : Tendsto v atTop (map u atTop)) {I : Type}
    (p q : List I) {f : I → Point 2} (hs : (p.map f ++ q.map f).Nodup)
    {j : ℕ → I → Site} (hj : ∀ y, Tendsto (fun i => point (v i) (j i y)) atTop (𝓝 (f y))) :
    Tendsto (fun i => Cloud.site (ν (v i)) z (v i) (p.map (j i)) (q.map (j i))) atTop
      (𝓝 (∑ l, Charge.coefficient (Charge.signs p.length q.length) l *
        (c ^ (p.length + q.length) * K _ l (f ∘ Fin.append p.get q.get)))) := by
  have hi : Function.Injective (f ∘ Fin.append p.get q.get) := by
    rwa [← List.nodup_ofFn, ← List.map_ofFn, List.ofFn_fin_append, List.ofFn_get,
      List.ofFn_get,List.map_append]
  simp only [Charge.site_expansion]
  exact tendsto_finsetSum _ fun l _ =>
    (h.spin hv l hi (y := fun i => j i ∘ Fin.append p.get q.get)
      (tendsto_pi_nhds.mpr fun _ => hj _)).const_mul _

include h in
theorem moving {v : ℕ → ℕ} (hv : Tendsto v atTop (map u atTop)) (hs : (P ++ N).Nodup)
    {j : ℕ → Point 2 → Site} (hj : ∀ y, Tendsto (fun i => point (v i) (j i y)) atTop (𝓝 y)) :
    Tendsto (fun i => Cloud.site (ν (v i)) z (v i) (P.map (j i)) (N.map (j i))) atTop
      (𝓝 (reading K c P N)) :=
  h.charged hv P N (f := id) (by simpa using hs) hj

include h in
theorem site (hs : (P ++ N).Nodup) :
    Tendsto (fun k => Cloud.site (ν k) z k (P.map (index k)) (N.map (index k))) (map u atTop)
      (𝓝 (reading K c P N)) :=
  tendsto_map'_iff.mpr (h.moving (v := u) le_rfl hs (j := fun i => index (u i))
    (fun y => (representative_limit y).comp h.late))

include h in
theorem mapped {I : Type} (p q : List I) (f : I → Point 2) (hs : (p.map f ++ q.map f).Nodup) :
    reading K c (p.map f) (q.map f) =
      ∑ l, Charge.coefficient (Charge.signs p.length q.length) l *
        (c ^ (p.length + q.length) * K _ l (f ∘ Fin.append p.get q.get)) := by
  refine tendsto_nhds_unique (h.site hs) ?_
  simp only [List.map_map]
  exact tendsto_map'_iff.mpr (h.charged (v := u) le_rfl p q hs
    (j := fun i => index (u i) ∘ f) (fun y => (representative_limit _).comp h.late))

include h in
theorem vacuum : reading K c [] [] = 1 :=
  tendsto_nhds_unique (h.site (P := []) (N := []) (by simp))
    (tendsto_const_nhds.congr fun _ => by simp [Cloud.site,siteMoment])

include h in
theorem unbalanced (hs : (P ++ N).Nodup) (he : P.length ≠ N.length) :
    reading K c P N = 0 := by
  refine tendsto_nhds_unique (h.site hs) (tendsto_const_nhds.congr fun k => ?_)
  rw [Cloud.site,(h.control.free k).siteMoment_unbalanced (by simpa using he)]
  simp

include h in
theorem pair {x y : Point 2} (he : x ≠ y) :
    reading K c [x] [y] = powerKernel Δ x y := by
  refine tendsto_nhds_unique (h.site (P := [x]) (N := [y]) (by simp [he])) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hl⟩ := h.control.near he hε
  filter_upwards [hl,(Metric.tendsto_nhds.mp (representative_limit x) _ hδ).filter_mono h.late,
    (Metric.tendsto_nhds.mp (representative_limit y) _ hδ).filter_mono h.late] with k hk hi hj
  simp only [List.map_cons,List.map_nil,Length.Return.Odd.site_pair (h.control.free k),Real.dist_eq]
  exact hk _ _ hi.le hj.le

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
