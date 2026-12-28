module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube

/-!
# Thin remote deletions with one signed insertion

The same small comparison is used twice. With the internal bonds intact
it controls the marginal ratio. With the inner cut already made it
controls the expectation of the inverse cut factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

/-- A comparison of weight marginals outside the marked region. -/
def AtScale (n w K : ℕ) (c : ℝ) (U Z V : Finset Site) : Prop :=
  Z.card * w ≤ K * n ∧
  (∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w) ∧
    ∀ x ∈ U, ∀ y ∈ V, c * n ≤ ‖x - y‖

variable {n w K l : ℕ} {c d : ℝ} {U Z V : Finset Site}

/-- The small-error estimate is simultaneous in all ambient volumes
and both retained edge sets. -/
def Local (K n w : ℕ) (c d : ℝ) : Prop :=
  ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond) (U S Z : Finset Site),
    E ⊆ D → D ⊆ internalBonds Ω →
    (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) → AtScale n w K c U Z S →
    ∀ a : ↥Ω → Circle, marginal (region Ω S) (Tube.weight betaChi o D) a ≤
      (1 + d) * marginal (region Ω S) (Tube.weight betaChi o E) a

theorem local_of_twist (ht : Current.BoundedTwist) (hc : 0 < c) (K : ℕ) (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      Local K n w c d := by
  obtain ⟨γ, hγ, hu⟩ := Tube.thinDeletion ht c hc K d hd
  refine ⟨γ, hγ, hu.mono fun n hn w hw hw' Ω o D E U S Z h hD hU hA =>
    hn w hw hw' Ω o D E U S Z h hD hU hA.1 hA.2.1 hA.2.2⟩

theorem AtScale.mono (h : AtScale n w K c U Z V) (hs : S ⊆ V) :
    AtScale n w K c U Z S :=
  ⟨h.1, h.2.1, fun x hx y hy => h.2.2 x hx y (hs hy)⟩

/-- Free graph reading with retained edge set D. -/
def read (o : ↥Ω) (D : Finset LatticeBond) (X : Observable) :=
  average (Tube.weight betaChi o D) (sample Ω X)

theorem Local.weighted (ht : Local K n w c d) (hd : 0 ≤ d)
    (ha : AtScale n w K c U Z (box (16*l) ∪ S))
    (hl : 3 ≤ l) (hs : Disjoint S (core l)) (hΩ : box (16*l) ⊆ Ω)
    (hS : S ⊆ Ω) (hD : D ⊆ internalBonds Ω) (hE : E ⊆ D)
    (hcore : internalBonds (box (16*l)) ⊆ E)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U)
    (hc : Angle.UniformCross Ω (ring l) (box l ∪ (wall l ∪ S)) C)
    (o : ↥Ω) {X H : Observable} (hX : Continuous X)
    (hx : DependsOn X (box l : Set Site)) (hH : Continuous H)
    (hh : DependsOn H (S : Set Site)) (hb : ∀ σ, |H σ| ≤ 1) :
    |read o D (fun σ => X σ * H σ) - read o E (fun σ => X σ * H σ)| ≤
      Real.exp (2 * C^2) * ((∫ σ, |X σ| ∂(freeCube l).toMeasure) * (3 * d)) := by
  have h₁ : box l ⊆ box (4 * l) := Cut.box_subset (by omega)
  have h₂ : box (4 * l) ⊆ Ω := (Cut.box_subset (by omega)).trans hΩ
  have h₃ : core l ⊆ box (16 * l) := Cut.box_subset (Nat.sub_le _ _)
  have hm := ht Ω o D E U (wall l ∪ S) Z hE hD hU
    (ha.mono (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)))
  have ht' : (D \ cut (box (4*l))) \ (E \ cut (box (4*l))) ⊆ D \ E := by
    intro e he
    obtain ⟨h₁', h₂'⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₃', h₄'⟩ := Finset.mem_sdiff.mp h₁'
    exact Finset.mem_sdiff.mpr ⟨h₃', fun h => h₂' (Finset.mem_sdiff.mpr ⟨h, h₄'⟩)⟩
  have hk := ht Ω o (D \ cut (box (4*l))) (E \ cut (box (4*l))) U (ring l) Z
    (Finset.sdiff_subset_sdiff hE (Finset.Subset.refl _))
    (Finset.sdiff_subset.trans hD) (fun e he => hU e (ht' he))
    (ha.mono (((core_contains (by omega : 1 ≤ l)).trans h₃).trans Finset.subset_union_left))
  have hi : internalBonds (core l ∪ wall l) ⊆ E := by rwa [core_wall]
  have h := (layers (by omega : 1 ≤ l) hs).compare (h₃.trans hΩ) hD hE hi o hd hc hm hk
    (continuous_sample hH) (sample_depends hS hh) (fun _ => hb _)
    (continuous_sample hX) (sample_depends (h₁.trans h₂) hx)
  have hz : DependsOn (fun σ => |X σ|) (box (4*l) : Set Site) :=
    fun ⦃_ _⦄ he => congrArg abs (hx (fun _ hi => he _ (h₁ hi)))
  rw [freeCube, ← average_induced betaChi o h₂ hX.abs hz]
  have he (z) : sample Ω H z * sample Ω X z = sample Ω (fun σ => X σ * H σ) z :=
    mul_comm _ _
  simp_rw [he] at h
  exact h

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
