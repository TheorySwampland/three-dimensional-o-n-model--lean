module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Delete.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube

/-! Thin remote deletions with one signed insertion, with one width for all
couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Delete
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

variable {n w K l : ℕ} {c d : ℝ} {U Z V : Finset Site}

/-- The small-error estimate is simultaneous in all ambient volumes
and both retained edge sets. -/
def Local (β : ℝ) (K n w : ℕ) (c d : ℝ) : Prop :=
  ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond) (U S Z : Finset Site),
    E ⊆ D → D ⊆ internalBonds Ω →
    (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) → AtScale n w K c U Z S →
    ∀ a : ↥Ω → Circle, marginal (region Ω S) (Tube.weight β o D) a ≤
      (1 + d) * marginal (region Ω S) (Tube.weight β o E) a

theorem local_of_twist (ht : Current.BoundedTwist) (hc : 0 < c) (K : ℕ) (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      ∀ β : ℝ, Coupling β → Local β K n w c d := by
  obtain ⟨γ, hγ, hu⟩ := Detect.Tube.thinDeletion ht c hc K d hd
  refine ⟨γ, hγ, hu.mono fun n hn w hw hw' β hβ Ω o D E U S Z h hD hU hA =>
    hn w hw hw' β hβ Ω o D E U S Z h hD hU hA.1 hA.2.1 hA.2.2⟩

/-- Free graph reading with retained edge set D. -/
def read (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) (X : Observable) :=
  average (Tube.weight β o D) (sample Ω X)

theorem weighted [Coupling β] (ht : Local β K n w c d) (hd : 0 ≤ d)
    (ha : AtScale n w K c U Z (box (16*l) ∪ S))
    (hl : 3 ≤ l) (hs : Disjoint S (core l)) (hΩ : box (16*l) ⊆ Ω)
    (hS : S ⊆ Ω) (hD : D ⊆ internalBonds Ω) (hE : E ⊆ D)
    (hcore : internalBonds (box (16*l)) ⊆ E)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U)
    (hc : Angle.UniformCross Ω (ring l) (box l ∪ (wall l ∪ S)) C)
    (o : ↥Ω) {X H : Observable} (hX : Continuous X)
    (hx : DependsOn X (box l : Set Site)) (hH : Continuous H)
    (hh : DependsOn H (S : Set Site)) (hb : ∀ σ, |H σ| ≤ 1) :
    |read β o D (fun σ => X σ * H σ) - read β o E (fun σ => X σ * H σ)| ≤
      Real.exp (2 * C^2) * ((∫ σ, |X σ| ∂(freeCube β l).toMeasure) * (3 * d)) := by
  have h₁ : box l ⊆ box (4 * l) := Cut.box_subset (by omega)
  have h₂ : box (4 * l) ⊆ Ω := (Cut.box_subset (by omega)).trans hΩ
  have h₃ : core l ⊆ box (16 * l) := Cut.box_subset (Nat.sub_le _ _)
  have hm := ht Ω o D E U (wall l ∪ S) Z hE hD hU
    (ha.mono (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)))
  have ht' : (D \ Delete.cut (box (4*l))) \ (E \ Delete.cut (box (4*l))) ⊆ D \ E := by
    intro e he
    obtain ⟨h₁', h₂'⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₃', h₄'⟩ := Finset.mem_sdiff.mp h₁'
    exact Finset.mem_sdiff.mpr ⟨h₃', fun h => h₂' (Finset.mem_sdiff.mpr ⟨h, h₄'⟩)⟩
  have hk := ht Ω o (D \ Delete.cut (box (4*l))) (E \ Delete.cut (box (4*l))) U (ring l) Z
    (Finset.sdiff_subset_sdiff hE (Finset.Subset.refl _))
    (Finset.sdiff_subset.trans hD) (fun e he => hU e (ht' he))
    (ha.mono (((core_contains (by omega : 1 ≤ l)).trans h₃).trans Finset.subset_union_left))
  have hi : internalBonds (core l ∪ wall l) ⊆ E := by rwa [core_wall]
  have h := compare (layers (by omega : 1 ≤ l) hs) (h₃.trans hΩ) hD hE hi o hd hc hm hk
    (continuous_sample hH) (sample_depends hS hh) (fun _ => hb _)
    (continuous_sample hX) (sample_depends (h₁.trans h₂) hx)
  have hz : DependsOn (fun σ => |X σ|) (box (4*l) : Set Site) :=
    fun ⦃_ _⦄ he => congrArg abs (hx (fun _ hi => he _ (h₁ hi)))
  rw [freeCube, ← average_induced β o h₂ hX.abs hz]
  have he (z) : sample Ω H z * sample Ω X z = sample Ω (fun σ => X σ * H σ) z :=
    mul_comm _ _
  simp_rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete
end
