module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Pilot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Fresh.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Neighbor
import Mathlib.Tactic.Linarith

/-! Each nonempty subtable of the old answers has its own collection of
separated heat baths. All those baths lie inside the visited parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

def erasureRadius {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) (i : ℕ)
    {H : Finset (Site × ℕ)} (S : Finset H) (p : H) :=
  t.freshRadius i (S.map ⟨Subtype.val, Subtype.val_injective⟩) p

section
variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)
    {U : Finset Site} (ω : t.Ω U) {i : ℕ} {a : ↥(t.B U)}

private theorem fresh_sub_parent (hi : i < t.f) {S : Finset (Site × ℕ)} {p : Site × ℕ}
    (hp : p.1 ∈ t.parent (location t.r ω a) i)
    (hselected : ∃ q ∈ t.selected ω, location t.r ω q = p.1) :
    move p.1 (box (t.freshRadius i S p)) ⊆ t.parent (location t.r ω a) i := by
  obtain ⟨q,hq,he⟩ := hselected
  intro y hy
  by_contra hn
  have hd := t.exterior_distance ω hi hq (by rwa [he]) hn
  rw [he] at hd
  have ht := sub_le_sub_right (t.height_mono (Nat.le_succ i)) t.σ
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.size.one ht)
    (Nat.cast_nonneg t.r)
  have hN : 0 ≤ (t.r:ℝ) * N^(t.height (i+1)-t.σ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.size.base.le _)
  have hu := ((Bridge.in_cube.mp hy).trans (t.freshRadius_real_boundary (i := i) (S := S) (p := p))).trans hm
  linarith only [hd,hu,hN]

end

theorem erasure_predict (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N),
      (R:ℝ)*m b ≤ 1 → t.Bounded →
      ∀ {U : Finset Site} (ω : t.Ω U) (i : ℕ) (z : t.Stops U) (a : ↥(t.B U)), i < t.f →
      ∀ (H : Finset (Site × ℕ)) (W : Finset Site),
      (∀ p ∈ H, p ∈ t.prior ω z i) →
      (∀ p ∈ H, p.1 ∈ t.parent (location t.r ω a) i) →
      Record.Separated t H →
      (∀ p ∈ H, p.1 ∉ t.child (location t.r ω a) i) →
      (∀ y ∈ W, y ∈ t.child (location t.r ω a) i ∨ y ∉ t.parent (location t.r ω a) i) →
      ∀ (ρ : Measure Ω) [IsFiniteMeasure ρ],
      (∀ D : Finset Site, D ⊆ t.parent (location t.r ω a) i → Stable b D ρ) →
      ∀ (axis : H → Fin 2) (S : Finset H),
        ∀ᵐ σ ∂ρ, |Energy.predict ρ W (fun τ => ∏ p ∈ S, t.θ * t.pilot p τ (axis p)) σ| ≤
          ∏ p ∈ S, t.θ * (K * leg (XY.freeState b) (t.erasureRadius i S p) /
            leg (XY.freeState b) (t.length p.val.2)) := by
  obtain ⟨K,hK,harm⟩ := White.Pilot.arm_ratio ht
  refine ⟨K,hK,?_⟩
  intro b R N t hR hb U ω i z a hi H W hprior hinside hsep hchild hW ρ _ hStable axis S
  let e : H ↪ Site × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let V := S.map e
  have hV : V ⊆ H := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hp
    exact j.property
  have hore (p) (hp : p ∈ H) := t.prior_origin ω (hprior p hp)
  have hAge (p) (hp : p ∈ H) : p.2 < i := (hore p hp).1
  have hSelected (p) (hp : p ∈ H) : ∃ q ∈ t.selected ω, location t.r ω q = p.1 := by
    obtain ⟨q,hq,he,_⟩ := (hore p hp).2
    exact ⟨q,hq,he.symm⟩
  obtain ⟨hSize,hApart⟩ := t.fresh_boxes ω hi hV hsep hAge hSelected hinside hchild hW
  have hmapped (p : H) (hp : p ∈ S) : p.val ∈ V := mem_map_of_mem e hp
  have he (p : H) :
      t.pilot p = White.Pilot.Neighbor.read b p.val.1 (t.length p.val.2) :=
    t.pilot_eq _ ((hAge p p.property).trans hi)
  have hm (p : H) (j : Fin 2) :
      Test (fun σ => t.θ * White.Pilot.Neighbor.read b p.val.1 (t.length p.val.2) σ j) 1 := by
    rw [← he]
    exact hb p j
  simp_rw [he]
  refine White.Pilot.Neighbor.predict_bound (t := t.erasureRadius i S) S hm
    (fun p hp => (hSize p (hmapped p hp)).1) ?_
    (fun p hp => (hSize p (hmapped p hp)).2.2) ?_ axis _ ?_
  · intro p hp
    apply hStable
    exact t.fresh_sub_parent ω (S := V) hi (hinside p p.property) (hSelected p p.property)
  · intro p hp q hq hpq
    exact hApart p (hmapped p hp) q (hmapped q hq) (Subtype.val_injective.ne hpq)
  · intro p hp σ
    rw [abs_mul, abs_of_nonneg t.theta_pos.le]
    apply mul_le_mul_of_nonneg_left _ t.theta_pos.le
    have hmass : (t.erasureRadius i S p : ℝ)*m b ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSize p (hmapped p hp)).2.1)
        (m_nonneg (Length.in_band b.property))).trans hR
    exact harm b p.val.1 _ _ (t.length_pos _) (hSize p (hmapped p hp)).1 hmass σ (axis p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
