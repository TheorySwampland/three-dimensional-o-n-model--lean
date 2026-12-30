module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Limit

/-! Pass uniform wall estimates to unreflected pairings of the continuum magnetic increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_bound)
open QFTInfra.Foundation
open Entry (block)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open Recovery.Plane.Transport (embed)
open Surface.Plane (shift_preserves)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Set (FieldLaw 2)}
    {δ B η c C : ℝ} {d : Design}

def diff (d : Design) (Q : FieldLaw 2) (j : ℕ) (x : Point 2) (i t : Fin 3) :=
  block d Q (j+1) x i t - block d Q j x i t

def delta (d : Design) (β : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :=
  Entry.row d β a (j+1) i t - Entry.row d β a j i t

private theorem delta_ae (d : Design) (β : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :
    ⇑(delta d β a j i t) =ᵐ[(XY.freeState β).toMeasure] increment d β a j i t := by
  have hm (k) : MemLp (d.column β a k i t) 2 (XY.freeState β).toMeasure :=
    (d.column_continuous β a k i t).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (Lp.coeFn_sub _ _).trans ?_
  exact (vector_ae (hm (j+1))).sub (vector_ae (hm j))

private theorem delta_inner {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {π : Ξ → SpinConfiguration 2} (d : Design) (β : Length.Band) (a : Spacing) (j : ℕ)
    (h : MeasurePreserving π ρ (XY.freeState β).toMeasure) (u : Site) (i t : Fin 3) :
    let X := delta d β a j i t
    let Z := increment d β a j i t
    ⟪embed h X,embed ((shift_preserves β u).comp h) X⟫_ℝ =
      ∫ σ, Z σ * Z (shift u σ) ∂(XY.freeState β).toMeasure := by
  intro X Z
  have he : embed ((shift_preserves β u).comp h) X = embed h (embed (shift_preserves β u) X) :=
    Lp.compMeasurePreserving_comp_apply X (shift_preserves β u) h
  rw [he,LinearIsometry.inner_map_map,L2.inner_def]
  have he' : ⇑X =ᵐ[(XY.freeState β).toMeasure] Z := delta_ae d β a j i t
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving X (shift_preserves β u),he',
    (shift_preserves β u).quasiMeasurePreserving.ae_eq_comp he'] with σ h₁ h₂ h₃
  rw [Real.inner_apply,h₂]
  exact congrArg (Z σ * ·) (h₁.trans h₃)

theorem continuum (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hK : Q ∈ K)
    (hB : 1 ≤ B) (hw : WallSeries d S K B δ) :
    ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (δ/4) ≤ ρ →
      ∀ i t, |⟪diff d Q j 0 i t,diff d Q j (Pi.single 0 (2*ρ)) i t⟫_ℝ| ≤
        price B δ ρ j ^ 2 := by
  obtain ⟨b,a,z,h⟩ := hQ
  obtain ⟨μ,_,π,G,r⟩ := Surface.exists_realization hS h
  filter_upwards [level_pair (b := b) (a := a) (z := z) (Q := Q) hB hw,
    eventually_gt_atTop 0] with j hj hpos ρ hρ hu hs i t
  cases j with
  | zero => exact (Nat.lt_irrefl _ hpos).elim
  | succ j =>
    let x : Point 2 := Pi.single 0 (2*ρ)
    let u (n : ℕ) := Collision.cell (a n) x
    have hx : Tendsto (fun n => Recovery.location (a n) (u n)) atTop (𝓝 x) :=
      Current.Lattice.Contact.rounded_tendsto h.fine x
    have h₁ (k) := Entry.root_limit r hS h hg hη hc hC d k i t
    have h₂ (k) := Entry.column_limit r hS h hg hη hc hC d k i t hx
    have ht := (((h₁ (j+1)).sub (h₁ j)).inner (𝕜 := ℝ) ((h₂ (j+1)).sub (h₂ j))).abs
    simp only [← map_sub,LinearIsometry.inner_map_map] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [hj hρ hu hs hK h u hx] with n hn
    have he := delta_inner d (b n) (a n) (j+1) (r.mesh n) (u n) i t
    dsimp only [delta] at he
    exact (congrArg abs he).le.trans (hn i t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series
end
