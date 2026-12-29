module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Divide
import Mathlib.Tactic.Ring

/-! One summand in the empirical approximation of a collar.
All preceding errors are read inside the inner wall, so they
only affect the coefficient of the resulting conditional row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {o : Site} {t h m : ℕ} {Y : Finset Site}

local notation "I" => core o t
local notation "J" => planeRecord o t
local notation "U" => wall o (8*t)
local notation "W" => wall o (24*t)
local notation "M" => hidden o t
local notation "D₀" => ring o t
local notation "V" => exteriorRecord o t h m Y
local notation "π₀" => Recovery.Block.Compact.Cut.law (collar o t)

open Recovery.Cell (information)

def entry (o : Site) (t : ℕ) (a b : Ω → ℝ) (σ : Ω) :=
  a σ * b σ / density (Recovery.Block.Compact.Cut.law (collar o t))
    (planeRecord o t ∪ wall o (24*t) ∪ wall o (8*t)) σ

variable {a b e : Ω → ℝ}

theorem entry_bounded (o : Site) (t : ℕ) (ha : Bounded a) (hb : Bounded b) :
    Bounded (entry o t a b) := by
  unfold entry
  simp only [div_eq_mul_inv]
  exact (ha.mul hb).mul (reciprocal_bounded _ _)

theorem entry_depends (ha : DependsOn a ((J ∪ U : Finset Site) : Set Site))
    (hb : DependsOn b ((J ∪ W : Finset Site) : Set Site)) :
    DependsOn (entry o t a b) (zone o t : Set Site) := by
  have hj : J ⊆ zone o t := planeRecord_subset o t
  have hu : U ⊆ zone o t := wall_subset_zone le_rfl (by omega)
  have hw : W ⊆ zone o t := wall_subset_zone (by omega) le_rfl
  have hd := (density_depends π₀ (J ∪ W ∪ U)).mono
    (coe_subset.mpr (union_subset (union_subset hj hw) hu))
  intro σ τ h
  exact congrArg₂ (· / ·)
    (congrArg₂ (· * ·) ((ha.mono (coe_subset.mpr (union_subset hj hu))) h)
      ((hb.mono (coe_subset.mpr (union_subset hj hw))) h)) (hd h)

theorem entry_row (hν : IsFreeBoundaryState betaChi ν) (ht : 1 ≤ t)
    (r : RecordRegion o t h m Y) {ι : Type} {H : Ω → ι → ℝ}
    (hH : ∀ i, Bounded (fun σ => H σ i)) (hY : ∀ i, DependsOn (fun σ => H σ i) (Y : Set Site))
    (ha : Bounded a) (hb : Bounded b) (he : Bounded e)
    (hA : DependsOn a ((J ∪ U : Finset Site) : Set Site))
    (hB : DependsOn b ((J ∪ W : Finset Site) : Set Site))
    (hE : DependsOn e (I : Set Site)) :
    ∃ (u : Ω → ℝ) (v : ι → Ω → ℝ), Bounded u ∧ (∀ i, Bounded (v i)) ∧
      (∀ i, DependsOn (v i) (Return.record o h (box m) : Set Site)) ∧
      ∀ i, ν.toMeasure[(fun σ => (e σ * entry o t a b σ) * H σ i) |
        information (planeBox m : Set Site)] =ᵐ[ν.toMeasure] fun σ => u σ * v i σ := by
  have p := physical_region o ht
  obtain ⟨u,v,hu,hv,h₁,h₂,h₃⟩ :=
    sealed_factors hν p r (Empirical.collar_divide o ht)
  have hA' := hA.mono (coe_subset.mpr (union_subset
    (show J ⊆ I ∪ J from subset_union_right) (p.inner_inside.trans subset_union_left)))
  have hB' := hB.mono (coe_subset.mpr (union_subset r.plane_inside r.outer_inside))
  have hE' := hE.mono (coe_subset.mpr (show I ⊆ I ∪ J from subset_union_left))
  have hY' (i : ι) := (hY i).mono (coe_subset.mpr r.lower_inside)
  let c (σ : Ω) := e σ * a σ * u σ
  let d (i : ι) (σ : Ω) := b σ * H σ i * v σ
  let w (i : ι) (σ : Ω) := (e σ * entry o t a b σ) * H σ i
  have hc : Bounded c := (he.mul ha).mul hu
  have hd (i) : Bounded (d i) := (hb.mul (hH i)).mul hv
  have hw (i) : Bounded (w i) := (he.mul (entry_bounded o t ha hb)).mul (hH i)
  have hci : DependsOn c ((I ∪ J : Finset Site) : Set Site) := by
    intro σ τ h
    unfold c
    rw [hE' h,hA' h,h₁ h]
  have hdo (i) : DependsOn (d i) (V : Set Site) := by
    intro σ τ h
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hB' h) (hY' i h)) (h₂ h)
  have hJU : I ∪ J ⊆ I ∪ V := union_subset_union (Subset.refl _) r.plane_inside
  have hwo (i) : DependsOn (w i) ((I ∪ V : Finset Site) : Set Site) := by
    have hT : J ∪ W ∪ U ⊆ I ∪ V := union_subset
      ((union_subset r.plane_inside r.outer_inside).trans subset_union_right)
      (p.inner_inside.trans subset_union_left)
    intro σ τ h
    have hi (x) (hx : x ∈ I ∪ J) := h x (hJU hx)
    have hv (x) (hx : x ∈ V) := h x (mem_union_right _ hx)
    have heq := ((density_depends π₀ _).mono (coe_subset.mpr hT)) h
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hE' hi)
      (congrArg₂ (· / ·) (congrArg₂ (· * ·) (hA' hi) (hB' hv)) heq)) (hY' i hv)
  refine erased_row hν r hw hwo hc hd hci hdo ?_
  intro i σ
  unfold c d entry
  calc
    _ = (e σ * a σ * (b σ * H σ i)) *
        (density ν (I ∪ V) σ / density π₀ (J ∪ W ∪ U) σ) := by ring
    _ = _ := by rw [h₃]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
