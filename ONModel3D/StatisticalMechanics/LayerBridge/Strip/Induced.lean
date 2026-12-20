module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Quotient
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Free

/-! The angular graph induced on an injective chart gives the free
window weight, os/vector/bridge.md, lines 21–34 and 50–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open PhaseDiagram

variable {T : Type} [AddCommGroup T] {β : ℝ} {ρ : T → ℝ}

def coupling (β : ℝ) (p : Site →+ T) (ρ : T → ℝ) (e : T × Fin 3) : ℝ :=
  β * ρ e.1 * ρ (torusTarget p e)

theorem coupling_nonneg (p : Site →+ T) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    0 ≤ coupling β p ρ :=
  fun e => mul_nonneg (mul_nonneg hβ (hρ e.1)) (hρ (torusTarget p e))

variable [DecidableEq T]

def induced (β : ℝ) (p : Site →+ T) (ρ : T → ℝ) (D : Finset Site) (e : T × Fin 3) : ℝ :=
  if e.1 ∈ D.image p ∧ torusTarget p e ∈ D.image p then coupling β p ρ e else 0

theorem induced_nonneg (p : Site →+ T) (D : Finset Site) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    0 ≤ induced β p ρ D := by
  intro e
  unfold induced
  split
  · exact coupling_nonneg p hβ hρ e
  · exact le_rfl

theorem induced_le (p : Site →+ T) (D : Finset Site) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    induced β p ρ D ≤ coupling β p ρ := by
  intro e
  unfold induced
  split
  · exact le_rfl
  · exact coupling_nonneg p hβ hρ e

variable {p : Site →+ T} {D : Finset Site}

theorem induced_weight [Fintype T] (hp : Set.InjOn p (neighborhood D : Set Site))
    (β : ℝ) (ρ : T → ℝ) (z : T → Circle) :
    Twist.graphWeight Prod.fst (torusTarget p) (induced β p ρ D) z =
      Separation.freeWeight β D (fun x => ρ (p x)) (fun x => z (p x.val)) := by
  have hmem (x : Site) (hx : x ∈ neighborhood D) : p x ∈ D.image p ↔ x ∈ D := by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem p⟩
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hp (subset_neighborhood D hy) hx he ▸ hy
  let W (e : T × Fin 3) := induced β p ρ D e * XY.re (z e.1 / z (torusTarget p e))
  let J := (incidentBonds D).image (torusEdge p)
  have hs : (∑ e, W e) = ∑ e ∈ J, W e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun e _ he => ?_
    have hn := (not_or.mp (mt (torus_edge_mem p D e).mpr he)).1
    unfold W induced
    rw [ite_eq_right (fun h => hn h.1), zero_mul]
  rw [Twist.graphWeight, Separation.freeWeight, XY.angleWeight]
  apply congrArg Real.exp
  refine hs.trans ?_
  unfold J
  rw [Finset.sum_image (torusEdge_injOn hp), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨hl, hr⟩ := endpoints_mem e.property
  have ht : torusTarget p (torusEdge p e.val) = p (target e.val) := by
    simp [torusTarget, torusEdge, target]
  simp only [W, induced, coupling, ht, show (torusEdge p e.val).1 = p e.val.1 from rfl,
    hmem _ hl, hmem _ hr, Separation.freeEdge, XY.freeCoupling, Pi.one_apply, mul_one]
  by_cases he : e.val.1 ∈ D ∧ target e.val ∈ D
  · simp only [ite_eq_left he, XY.bondCharge, XY.inside, dite_eq_left he.1, dite_eq_left he.2]
    rfl
  · simp [he]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
