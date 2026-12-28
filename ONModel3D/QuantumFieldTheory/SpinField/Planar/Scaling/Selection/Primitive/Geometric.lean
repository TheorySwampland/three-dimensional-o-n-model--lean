module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Isolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization

/-! Isolated stationary arcs suffice for convergence of all formal
sheets. One nonzero element selects the branch, and an open set of
directions avoids its zero locus. The observations fixing the fiber
are precisely the convergent coordinates of the chosen projection. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open MvPowerSeries Selection.Terminal Selection.Branch Selection.Projection
open Selection.Normalization Selection.Ramification
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β α : Type} [Fintype ι] [Fintype β] {F : ι → Formal ι}

theorem IsolatedConverges.splits (h : IsolatedConverges F)
    {P : Ideal (Formal ι)} (hP : P ∈ (stationaryIdeal F).minimalPrimes)
    {u : Formal β →ₐ[ℂ] Formal ι} (hf : FiniteBase P u) (hs : FormalSheets P u) :
    Splits P u := by
  obtain ⟨κ,_,m,h0,A,hi,hd,hn,hc⟩ := hs
  refine ⟨β,κ,inferInstance,inferInstance,m,h0,A,hi,hd,hn,hc,fun k i => ?_⟩
  have := hP.isPrime
  have : IsDomain (Formal β) := NoZeroDivisors.to_isDomain _
  let _ := (restriction P u).toAlgebra
  have : Module.Finite (Formal β) (Formal ι ⧸ P) := hf.2.2
  have hv : Function.Injective (monomialTarget m h0).toRingHom := target_injective h0 hi
  have hj := sheet_injective _ hv (A k).toRingHom (hc k)
  obtain ⟨D,hD,hx⟩ := separator hP
  let π := (A k).comp (Ideal.Quotient.mkₐ ℂ P)
  have hz : π D ≠ 0 :=
    (map_eq_zero_iff _ hj).not.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr hD)
  apply conv_of_generic_lines hz
  intro w hw
  let a := (line w).comp π
  have ha (j : ι) : a (F j) = 0 := by
    have hp : F j ∈ P := hP.le (Ideal.subset_span (Set.mem_range_self j))
    change line w (A k (Ideal.Quotient.mk P (F j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,map_zero]
  have hu (j : β) : constantCoeff (u (X j)) = 0 := by
    by_contra he
    have := local_formal u
    have hh := isUnit_of_map_unit u _ (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he))
    rw [isUnit_iff_constantCoeff,constantCoeff_X] at hh
    exact not_isUnit_zero hh
  have hl (j : β) : Conv (a (u (X j))) := by
    change Conv (line w (A k (restriction P u (X j))))
    rw [hc,monomialTarget,substAlgHom_X,line_monomial]
    exact (Conv.C _).mul ((Conv.X ()).pow _)
  exact h β _ hf.1 hu a (local_formal _) ha hl (isolated_of_finite hf hx a hw) i

theorem IsolatedConverges.probe (h : IsolatedConverges F) {T : Observation ι α}
    (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, constantCoeff (F i) = 0) (hz : ∀ i, T.seed (T.row i) = 0)
    (hr : ∀ z, FiniteReading F (fun a => T.lift a z)) : AnalyticProbe F := by
  apply Normalization.probe hg hm hf hz hr
  intro P hP
  have := hP.isPrime
  obtain ⟨γ,_,u,hb,hs⟩ := complete_sheets P
  exact ⟨γ,inferInstance,u,hb,h.splits hP hb hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
