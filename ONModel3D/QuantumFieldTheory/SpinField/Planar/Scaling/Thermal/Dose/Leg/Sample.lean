module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Contraction

/-! The same cofinal tail supports every charge configuration.
Only the moving points of a fixed separated configuration require
continuity. No claim is made at other magnetic cluster laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress.Fusion
open QFTInfra.Foundation
open Collision.Ring (factor spinUnit Stack)
open Collision.Odd (Target singleAt blend)
open NonGaussian.Harmonic.Spatial (index point)
open NonGaussian.Harmonic.Magnetic (mesh vanishing)
open Stress.Fusion.Charge (reading representative_limit)
open Bond (price)
open scoped Topology

open Crossing (Spectrum)
open StatisticalMechanics.PhaseDiagram

structure Sample (ν : State) (z : UnitFn) (K : Kernel 2) (Δ c : ℝ) (u : ℕ → ℕ) : Prop where
  late : Tendsto u atTop atTop
  control : Ring.Control ν z (price Δ late)
  pos : 0 < c
  spin : ∀ {v : ℕ → ℕ}, Tendsto v atTop (map u atTop) →
    ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Function.Injective x →
    ∀ {y : ℕ → Fin n → Site}, Tendsto (fun i => point (v i) ∘ y i) atTop (𝓝 x) →
      Tendsto (fun i => spinUnit z (v i)^n * spinMoment (N := 2) ν l (y i)) atTop
        (𝓝 (c^n * K n l x))

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u : ℕ → ℕ}
    {A B P N P' N' : List (Point 2)} {m n : ℕ}

theorem sample {Q : FieldLaw 2} {μ : Spectrum} {S : LatticeFamily} {f : RealTest}
    {hS : IsRawField S} (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (hQ : Q ∈ clusterLaws ν S f) (d : Bond.Radial Q Δ μ) :
    ∃ u, Sample ν (adjust d.chargeUnit (probeUnit ν S f)) d.K Δ (Real.sqrt 2)⁻¹ u := by
  obtain ⟨u,hu,hl⟩ := hb.dyadic hν hf hQ
  refine ⟨u,hu,hb.charge_control hν hf d hu hl.1,by positivity,?_⟩
  intro v hv n l x hx y hy
  have ht : Tendsto (fun k => law ν S (probeUnit ν S f) (mesh k)) (map u atTop) (𝓝 Q) :=
    tendsto_map'_iff.mpr hl.1
  have hw : Tendsto v atTop atTop := hv.mono_right hu
  have hr := Sphere.point d hν hS hf (vanishing hw) (ht.comp hv) l hx (x := y) hy
  refine (hr.const_mul ((Real.sqrt 2)⁻¹ ^ n)).congr fun i => ?_
  simp only [Function.comp_apply,Sphere.unit,spinUnit,adjust,Bond.Radial.chargeUnit,div_eq_mul_inv,mul_pow]
  ring

namespace Sample

variable (h : Sample ν z K Δ c u)

include h in
theorem fixed (l : Fin m → Fin 2) {x : Config 2 m} (hx : Function.Injective x) :
    Tendsto (fun k => spinUnit z k ^ m * spinMoment (N := 2) ν l (index k ∘ x))
      (map u atTop) (𝓝 (c ^ m * K m l x)) := by
  rw [tendsto_map'_iff]
  exact h.spin (v := u) le_rfl l hx (y := fun i => index (u i) ∘ x)
    (tendsto_pi_nhds.mpr fun _ => (representative_limit _).comp h.late)

include h in
theorem charged {v : ℕ → ℕ} (hv : Tendsto v atTop (map u atTop)) {I : Type}
    (p q : List I) {f : I → Point 2} (hs : (p.map f ++ q.map f).Nodup)
    {j : ℕ → I → Site} (hj : ∀ y, Tendsto (fun i => point (v i) (j i y)) atTop (𝓝 (f y))) :
    Tendsto (fun i => Cloud.site ν z (v i) (p.map (j i)) (q.map (j i))) atTop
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
    Tendsto (fun i => Cloud.site ν z (v i) (P.map (j i)) (N.map (j i))) atTop
      (𝓝 (reading K c P N)) :=
  h.charged hv P N (f := id) (by simpa using hs) hj

include h in
theorem site (hs : (P ++ N).Nodup) :
    Tendsto (fun k => Cloud.site ν z k (P.map (index k)) (N.map (index k))) (map u atTop)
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
  rw [Cloud.site,siteMoment_unbalanced h.control.free (by simpa using he)]
  simp

include h in
theorem pair {x y : Point 2} (he : x ≠ y) :
    reading K c [x] [y] = powerKernel Δ x y := by
  refine tendsto_nhds_unique (h.site (P := [x]) (N := [y]) (by simp [he])) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hl⟩ := h.control.near he hε
  filter_upwards [hl,(Metric.tendsto_nhds.mp (representative_limit x) _ hδ).filter_mono h.late,
    (Metric.tendsto_nhds.mp (representative_limit y) _ hδ).filter_mono h.late] with k hk hi hj
  simp only [List.map_cons,List.map_nil,Cloud.site_pair h.control.free,Real.dist_eq]
  exact hk _ _ hi.le hj.le

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
