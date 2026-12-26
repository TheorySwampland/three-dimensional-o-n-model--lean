module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Uniform

/-! Transfer estimates of separated continuum words to independent
finite lattice windows. Only the two signs must stay in separated sets.
Within one sign we pay for the exceptional event of a near pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {α : Type*} {L : Filter α} {n : α → ℕ} {P N : α → List Dose} {k l : ℕ}
    {A B : Set (Point 2)} {ρ ε η c : ℝ}

theorem Local.read (hP : Local L n P k A) (hN : Local L n N l B)
    (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) (hn : Tendsto n L atTop)
    (hA : IsCompact A) (hB : IsCompact B) (hρ : 0 < ρ) (hab : Apart ρ A B)
    (hε : 0 ≤ ε) (hη : 0 < η)
    (hc : ∀ᶠ a in L, ∀ p q, Picks (P a) p → Picks (N a) q →
      (p.map (point (n a)) ++ q.map (point (n a))).Nodup →
      |Spot.list ν z (p.map (point (n a))) (q.map (point (n a))) - c| ≤ ε) :
    ∀ᶠ a in L, |(table ν z (n a) (P a) (N a)).re - c| ≤ ε + η := by
  let C := (k.factorial : ℝ) * (8 * Ring.factor Δ ρ)^k + |c|
  let D := C * ((k+l : ℕ):ℝ)^2
  have hC : 0 ≤ C := by
    have := Ring.factor_pos Δ hρ
    unfold C
    positivity
  have hD : 0 ≤ D := mul_nonneg hC (sq_nonneg _)
  let e := η / 2 / (D+1)
  have he : 0 < e := by unfold e; positivity
  have he' : D * e ≤ η / 2 := by
    rw [mul_comm, show e = η / 2 / (D+1) from rfl,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ,hδ,hs⟩ := (hP.append hN hρ hab).scattered e he
  have hhalf : 0 < η/2 := by positivity
  filter_upwards [hP.length,hN.length,hP.prob,hN.prob,hP.supported,hN.supported,hs,hc,
    hn.eventually (site_dist_bound h.toRegular hg hρ),
    hn.eventually (uniform h k l (hA.union hB) hδ hhalf)]
    with a hk hl hp hq hpa hqb hs hc hbound hu
  have ha {p} (h1 : Picks (P a) p) {i} (hi : i ∈ p) : point (n a) i ∈ A :=
    hpa.spots h1 _ (List.mem_map_of_mem hi)
  have hb {q} (h1 : Picks (N a) q) {i} (hi : i ∈ q) : point (n a) i ∈ B :=
    hqb.spots h1 _ (List.mem_map_of_mem hi)
  rw [table_sample]
  refine (sample_pair_close_near hp hq he.le hs (add_nonneg hhalf.le hε) hC ?_ ?_).trans ?_
  · intro p q h1 h2
    have hu := hbound p q (fun _ hi _ hj => hab _ (ha h1 hi) _ (hb h2 hj))
    rw [h1.length_eq,hk] at hu
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rwa [abs_of_nonneg (site_nonneg h.free z _ _ _)]
  · intro p q h1 h2 hpair
    have hm (i) (hi : i ∈ p ++ q) : point (n a) i ∈ A ∪ B :=
      (List.mem_append.mp hi).imp (ha h1) (hb h2)
    exact (abs_sub_le _ _ _).trans (add_le_add
      (hu p q (h1.length_eq.trans hk) (h2.length_eq.trans hl) hm hpair)
      (hc p q h1 h2 (nodup_point hδ hpair)))
  · rw [List.length_append,hk,hl,← mul_assoc C]
    change η/2 + ε + D * e ≤ ε + η
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
