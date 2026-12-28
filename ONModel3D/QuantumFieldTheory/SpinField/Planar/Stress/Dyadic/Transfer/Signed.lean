module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Exchange

/-! Recover the signed change after noise averaging and centering.
The constant subtracted by centering is paid with the same signed
error, since both position terms have exactly zero mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Root.Trim

variable {I K : Type} [Fintype I] [Fintype K] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {p : Part} {r : ℕ} {M E : ℝ}

theorem ChangeBound.average (h : ChangeBound T U e ν M p E)
    (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (ht : ∀ u, DependsOn (U.signal u) (box r : Set Site)) :
    (∫ σ, |(fullRead T ν M p σ - fullRead U ν M p σ) -
      (positionRead T ν p σ - positionRead U ν p σ)| ∂ν.toMeasure) ≤ E := by
  have h₁ := observedError_integrable ν M p hS hV
  have h₂ := observedError_integrable ν M p hT hW
  have hi := h.integrable.abs
  have hle := h.bound
  rw [integral_prod _ hi] at hle
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    hi.integral_prod_left ?_) hle
  filter_upwards [fullRead_identity ν p hM hS hV hs, fullRead_identity ν p hM hT hW ht,
    h₁.prod_right_ae, h₂.prod_right_ae] with σ ha hb hi hj
  rw [sub_sub_sub_comm]
  change |(fullRead T ν M p - positionRead T ν p) σ -
    (fullRead U ν M p - positionRead U ν p) σ| ≤ _
  rw [ha, hb]
  let g := fun ξ => observedError U ν M p (σ, ξ)
  have hp := preserving_noise e
  have hm := integral_map hp.aemeasurable (f := g)
    (by rw [hp.map_eq]; exact hj.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  change |(∫ ξ, observedError T ν M p (σ, ξ) ∂Grid.noise I) - ∫ ξ, g ξ ∂Grid.noise K| ≤ _
  rw [hm]
  have hk : Integrable (fun ξ => g (noise e ξ)) (Grid.noise I) :=
    hp.integrable_comp_of_integrable hj
  rw [← integral_sub hi hk]
  exact abs_integral_le_integral_abs

theorem ChangeBound.centered (h : ChangeBound T U e ν M p E)
    (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (ht : ∀ u, DependsOn (U.signal u) (box r : Set Site)) :
    (∫ σ, |(Grid.centered ν (fullRead T ν M p) σ - Grid.centered ν (fullRead U ν M p) σ) -
      (positionRead T ν p σ - positionRead U ν p σ)| ∂ν.toMeasure) ≤ 2 * E := by
  obtain ⟨hi, h₁⟩ := positionRead_zero ν p hS hV
  obtain ⟨hj, h₂⟩ := positionRead_zero ν p hT hW
  have ha := fullRead_integrable ν p hM hS hV hs
  have hb := fullRead_integrable ν p hM hT hW ht
  have hz : (∫ σ, (positionRead T ν p - positionRead U ν p) σ ∂ν.toMeasure) = 0 := by
    rw [integral_sub' hi hj, h₁, h₂, sub_zero]
  have he : Grid.centered ν (fullRead T ν M p) - Grid.centered ν (fullRead U ν M p) =
      Grid.centered ν (fullRead T ν M p - fullRead U ν M p) := by
    funext σ
    simp only [Grid.centered, Pi.sub_apply, integral_sub ha hb]
    ring
  change (∫ σ, |(Grid.centered ν (fullRead T ν M p) - Grid.centered ν (fullRead U ν M p)) σ -
    (positionRead T ν p - positionRead U ν p) σ| ∂ν.toMeasure) ≤ _
  rw [he]
  exact (centered_error_le (ha.sub hb) (hi.sub hj) hz).trans
    (mul_le_mul_of_nonneg_left (h.average hM hS hV hT hW hs ht) zero_le_two)

variable {X : Observable} {R L : ℝ}

theorem change_affine_bound (f : Option K ≃ I) (hν : IsFreeBoundaryState betaChi ν)
    (hM : 1 ≤ M) (hz : T.pos (f none) = 0) (hy : ∀ j, U.pos j = T.pos (f (some j)))
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (ht : ∀ u, DependsOn (U.signal u) (box r : Set Site))
    (hX : Integrable X ν.toMeasure)
    (hr : (∫ σ, |X σ - (Grid.centered ν (fullRead T ν M p) σ -
      Grid.centered ν (fullRead U ν M p) σ)| ∂ν.toMeasure) ≤ R)
    (he : ChangeBound T U e ν M p E) (hL : 0 < L) :
    wallReading ν X r ≤ R + 2 * E +
      (L * Table.affineCost U.pos (polarization p)
        (Table.changeDistance ν r f T.signal T.velocity U.signal U.velocity) +
        Table.affineCost U.pos (polarization p) (Table.speedCost ν f T.velocity U.velocity) / L) := by
  have hi : Integrable (Grid.centered ν (fullRead T ν M p)) ν.toMeasure :=
    (fullRead_integrable ν p hM hS hV hs).sub (integrable_const _)
  have hj : Integrable (Grid.centered ν (fullRead U ν M p)) ν.toMeasure :=
    (fullRead_integrable ν p hM hT hW ht).sub (integrable_const _)
  let A := Grid.centered ν (fullRead T ν M p) - Grid.centered ν (fullRead U ν M p)
  let B := positionRead T ν p - positionRead U ν p
  have h₁ : MeanAbs ν.toMeasure (fun σ => X σ - A σ) R := ⟨hX.sub (hi.sub hj), hr⟩
  have h₂ : MeanAbs ν.toMeasure (fun σ => A σ - B σ) (2 * E) :=
    ⟨(hi.sub hj).sub ((positionRead_zero ν p hS hV).1.sub (positionRead_zero ν p hT hW).1),
      he.centered hM hS hV hT hW hs ht⟩
  have hh := (h₁.add h₂).bound
  simp only [sub_add_sub_cancel] at hh
  exact Table.change_affine f _ hν hz hy hS hV hT hW hX hh r hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
