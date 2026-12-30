module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Contact
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim

/-! Exchanging the two factors of a pair preserves its entire density.
For small enough preparations both orientations are admissible pairs.
The two sites are separated by every intermediate coordinate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Stress.Fixed.Construction.Displacement (coord_le)
open Wall (Pair vacuum)
open Wall.Separation
open scoped Classical Topology

def exchange (p : Pair) : Pair :=
  if h : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X then h.choose else p

theorem exchange_source (p : Pair) : (exchange p).source = p.source := by
  unfold exchange
  split
  · rename_i h
    funext σ
    rw [Pair.source,Pair.source,h.choose_spec.1,h.choose_spec.2,mul_comm]
  rfl

theorem exchange_measure (p : Pair) : fieldMeasure (exchange p) = fieldMeasure p := by
  apply Subtype.ext
  change vacuum.withDensity (ENNReal.ofReal ∘ (exchange p).source) =
    vacuum.withDensity (ENNReal.ofReal ∘ p.source)
  rw [exchange_source]

structure Spans (p : Pair) (r v : ℕ) : Prop where
  near : DependsOn p.X (box r : Set Site)
  far : DependsOn p.Y (move (Axial.origin v) (box r) : Set Site)
  gap : r < v

variable {p : Pair} {r v a : ℕ}

private theorem moved {x : Site} (hx : x ∈ move (Axial.origin v) (box r)) :
    2*(v:ℤ) - r ≤ x 2 := by
  have hh := (abs_le.mp (Stiffness.Geometry.mem_move_box.mp hx 2)).1
  rw [Axial.origin,Pi.single_eq_same] at hh
  omega

theorem Spans.exchange_eq (h : Spans p r v) : (exchange p).X = p.Y ∧ (exchange p).Y = p.X := by
  have hn : neighborhood (move (Axial.origin v) (box r)) ⊆ move (Axial.origin v) (box (r+1)) :=
    (XY.Current.Packing.neighborhood_move_subset _ _).trans
      (Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box r))
  have hd : (box r : Set Site) ⊆ (move (Axial.origin v) (box (r+1)) : Set Site)ᶜ := by
    intro x hx hy
    have h₁ := (coord_le hx 2).2
    have h₂ := moved hy
    have h₃ := h.gap
    omega
  have he : ∃ q : Pair, q.X = p.Y ∧ q.Y = p.X :=
    ⟨⟨_,_,hn,p.Y,p.X,h.far,h.near.mono hd,p.far_nonneg,p.near_nonneg⟩,rfl,rfl⟩
  rw [exchange,dite_eq_left he]
  exact he.choose_spec

theorem Spans.sides (h : Spans p r v) (hr : r ≤ a) (hv : a ≤ v) :
    DependsOn (exchange p).X (Stiffness.Markov.upper 2 a) ∧ DependsOn (exchange p).Y (Stiffness.Markov.lower 2 a) := by
  rw [h.exchange_eq.1,h.exchange_eq.2]
  refine ⟨h.far.mono (fun x hx => ?_),h.near.mono (fun x hx => ?_)⟩
  · change (a:ℤ) ≤ x 2
    have := moved hx
    omega
  · change x 2 ≤ (a:ℤ)
    exact (coord_le hx 2).2.trans (by exact_mod_cast hr)

theorem Spans.source (h : Spans p r v) : DependsOn p.source (box (3*v) : Set Site) := by
  have h₀ := h.gap
  have h₁ : (move (Axial.origin v) (box r) : Set Site) ⊆ (box (3*v) : Set Site) := by
    intro x hx
    refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
    have hv := abs_le.mp (Stiffness.Geometry.mem_move_box.mp hx i)
    simp only [Axial.origin,Pi.single_apply] at hv
    split at hv <;> omega
  intro σ τ he
  exact congrArg₂ (· * ·) ((h.near.mono
    (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))) he) ((h.far.mono h₁) he)

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {t : ℝ}

theorem Ready.spans (hr : Ready Y k m) (hn : Tendsto N l atTop) (ht : 0 < t) (hm : 2*t < Axial.far m)
    (a : Γ) : ∀ᶠ z : ℕ × ι in atTop.curry l,
      Spans (H.experiments Y k m z a) (radius (Axial.width z.1) (N z.2)) (2^m*N z.2) := by
  by_cases h : a = 0
  · subst a
    filter_upwards [Cross.geometry hn ht hm] with z hz
    refine ⟨?_,?_,by obtain ⟨_,_,_⟩ := hz; omega⟩
    · rw [(ordinary Y k m z).1]; exact fun _ _ _ => rfl
    · rw [(ordinary Y k m z).2]; exact fun _ _ _ => rfl
  let c : Label Γ := ⟨a,h⟩
  filter_upwards [Cross.geometry hn ht hm,hr c] with z hz hc
  obtain ⟨h₁,h₂,h₃⟩ := hz
  refine ⟨Cross.inside (K := (Y c).K) (d := P.bottom (H.charge c)) h₁ le_rfl hc.1,?_,by omega⟩
  intro σ τ he
  rw [hc.2 σ,hc.2 τ,Axial.shifted_eq,Axial.shifted_eq]
  exact congrArg _ (congrArg _ (read_depends h₁ (transpose ((Y c).K z.1 z.2))
    (fun x hx => he _ ((mem_move _ x).mpr hx))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane
end
