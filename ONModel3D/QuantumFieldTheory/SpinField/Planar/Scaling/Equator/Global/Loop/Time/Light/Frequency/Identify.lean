module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! # From the signed transfer tests to the two limiting spectral sectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

open Ultra
open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]
  (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
  {r : ι → ℝ} (hr : ∀ i, 0 < r i) {V : Ultrafilter ι} (hr' : Tendsto r V atTop)
  {n : ι → ℕ} (hnInf : Tendsto n V atTop)
  {s : ℝ} (hs : 0 < s) (X Y : operators E) (u v : sections E) (odd : Bool)

/-- A lattice-scale cancellation on this pair of external states.
Only the two fixed probe polynomials are tested. -/
def Vanishes (A : ∀ i, E i →L[ℂ] E i) (V : Ultrafilter ι) (r : ι → ℝ) (s : ℝ)
    (X Y : operators E) (u v : sections E) (odd : Bool) : Prop :=
  ∀ᶠ κ : ℝ in 𝓝[>] 0, Tendsto (fun i =>
    ⟪u.val i,displaced (A i) (X.val i) (Y.val i) odd (order κ (r i))
      (Energy.ticks (r i) s) (v.val i)⟫_ℂ) V (𝓝 0)

include hr' hnInf hs in
theorem identify (h : Vanishes A V r s X Y u v odd) :
    let D := Energy.motion A hp hn hr
    let H := D.evolution V ((s:ℂ)*I)
    ⟪H (vector V u),operator V X (part D V odd (operator V Y (H (vector V v))))⟫_ℂ =
      phase odd * ⟪H (vector V u),operator V Y
        (part D V odd (operator V X (H (vector V v))))⟫_ℂ := by
  let D := Energy.motion A hp hn hr
  let H := D.evolution V ((s:ℂ)*I)
  let a := H (vector V u)
  let b := H (vector V v)
  let M (P Q : operators E) (κ : ℝ) :=
    ⟪a,operator V P (operator V (filters A hp hn r odd κ) (operator V Q b))⟫_ℂ
  have hl (P Q : operators E) : Tendsto (M P Q) (𝓝[>] 0)
      (𝓝 ⟪a,operator V P (part D V odd (operator V Q b))⟫_ℂ) :=
    ((innerSL ℂ a).continuous.comp (operator V P).continuous).continuousAt.tendsto.comp
      (filter_limit A hp hn hr hr' odd hnInf (operator V Q b))
  have hz := centered_zero A hp hn hr' hs X Y u v odd
    (F := fun κ => M X Y κ - phase odd * M Y X κ) h
    (fun _ => centered_limit A hp hn hr hr' hs X Y u v odd)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hl X Y).sub ((hl Y X).const_mul (phase odd))) hz)

include hr' hnInf hs in
theorem heat_pair (hc : ∀ᶠ i in V, Commute (X.val i) (Y.val i))
    (h : ∀ odd : Bool, Vanishes A V r s X Y u v odd) :
    let D := Energy.motion A hp hn hr
    let H := D.evolution V ((s:ℂ)*I)
    let a := H (vector V u)
    let b := H (vector V v)
    let P := (D.regular V).starProjection
    ⟪a,operator V X (operator V Y b)⟫_ℂ = ⟪a,operator V X (P (operator V Y b))⟫_ℂ ∧
    ⟪a,operator V X (operator V Y b)⟫_ℂ = ⟪a,operator V Y (P (operator V X b))⟫_ℂ :=
  pair (Energy.motion A hp hn hr) V (operator_commute V hc)
    (fun odd => identify A hp hn hr hr' hnInf hs X Y u v odd (h odd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
