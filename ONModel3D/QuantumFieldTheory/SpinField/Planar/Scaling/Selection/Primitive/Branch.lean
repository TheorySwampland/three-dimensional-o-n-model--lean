module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Convergence

/-! A finite family of convergent branch parametrizations suffices for
the transverse test if the kernels descend and each branch map is strongly
injective. The observations on a branch need no separate convergence
hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open MvPowerSeries Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Approx (Conv convergent)

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {F : ι → MvPowerSeries ι ℂ}

theorem Growth.pullback {β : Type} [Fintype β]
    (h : Growth T) (A : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries β ℂ)
    (ha : IsLocalHom A) (hf : ∀ i, A (F i) = 0) (hx : ∀ i, Conv (A (X i)))
    {p : α → MvPowerSeries ι ℂ} (hp : ∀ z, ∀ a : Stationary F,
      a.val (p z) = T.lift a.val z) (z : α) : Conv (A (p z)) := by
  have hz (i : ι) : constantCoeff (euler (A (X i))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_euler,map_zero,Nat.cast_zero,zero_mul]
  exact h.converges (p := A ∘ p) (q := fun i => euler (A (X i)))
    (constant_pullback A ha hf hp) (euler_pullback A ha hf hp)
    hz (fun i => euler_conv (hx i)) z

theorem Growth.probe {κ : Type} [Finite κ] {β : κ → Type} [∀ i, Fintype (β i)]
    (h : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, constantCoeff (F i) = 0)
    (hz : ∀ i, T.seed (T.row i) = 0) (hr : ∀ z, FiniteReading F (fun a => T.lift a z))
    (A : ∀ i, MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries (β i) ℂ)
    (hl : ∀ i, IsLocalHom (A i)) (hx : ∀ i j, Conv (A i (X j)))
    (hk : (⨅ i, RingHom.ker (A i)) = (stationaryIdeal F).radical)
    (he : ∀ i, Extended (RingHom.ker (A i))) (hs : ∀ i, Strong (A i)) : AnalyticProbe F := by
  choose p hp using fun z => (hr z).formal
  refine Branch.probe A T hm hf hz hr hl hk he hs ?_
  intro z i
  have hu (j : ι) : A i (F j) = 0 := by
    have hF : F j ∈ (stationaryIdeal F).radical :=
      Ideal.le_radical (Ideal.subset_span (Set.mem_range_self j))
    rw [← hk] at hF
    exact Ideal.mem_iInf.mp hF i
  refine ⟨⟨A i (p z),h.pullback (A i) (hl i) hu (hx i) hp z⟩,fun b hb => ?_⟩
  have hlocal := hl i
  let a : Stationary F := ⟨b.comp (A i),⟨fun x he => isUnit_of_map_unit (A i) x
    (isUnit_of_map_unit b _ he)⟩,fun j => by rw [AlgHom.comp_apply,hu,map_zero]⟩
  exact (hp z a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
