module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Algebra

/-! Recover convergent representatives of all scalar observations on
the reduced stationary set. Convergence of isolated arcs for the force
suffices even for an auxiliary family of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open Selection.Terminal Selection.Linear Selection.Branch Selection.Valuation Selection.Projection
open Selection.Geometric Selection.Normalization
open UniqueCFT.Rigidity.Approx (convergent)

variable {ι α : Type} [Fintype ι] {F : ι → Formal ι} {T : Observation ι α}

/-- Additional observed words may be inserted after choosing the
projection sheets. They need no marker of their own. -/
theorem trace (hi : IsolatedConverges F) (hg : Growth T) (hj : JetReading F T) :
    T.AnalyticTrace F := by
  classical
  choose p hp using fun z => (hj.finite z).formal
  let S := (stationaryIdeal F).minimalPrimes
  have : Finite S := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).to_subtype
  have h (P : S) : Extended P.val ∧
      ∀ z, ∃ y : convergent ι, p z - inclusion ι y ∈ P.val := by
    have := P.property.isPrime
    obtain ⟨β,_,u,hb,hs⟩ := Ramification.complete_sheets P.val
    exact on_branch P.property.le hb (hi.splits P.property hb hs) hg hp
  intro z
  let I (P : S) := P.val.comap (inclusion ι)
  choose q hq using fun P => (h P).2 z
  obtain ⟨y,hy⟩ := Branch.glue I q (x := p z) (fun P => (h P).1.ge (hq P))
  have hd : p z - inclusion ι y ∈ (stationaryIdeal F).radical := by
    rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
    exact fun P hP => (h ⟨P,hP⟩).1.le (Ideal.mem_iInf.mp hy ⟨P,hP⟩)
  refine ⟨y,fun a ha hf => ?_⟩
  have he : a (p z - inclusion ι y) = 0 := (stationary_iff a).mp hf hd
  rw [map_sub,sub_eq_zero] at he
  exact (hp z ⟨a,ha,hf⟩).symm.trans he

open ObservationRing

/-- The measured period fixes the projections needed for every scalar
family. Centering does not change their directional derivatives. -/
theorem isolated (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, MvPowerSeries.constantCoeff (F i) = 0) (hj : JetReading F T) :
    IsolatedConverges F := by
  let C := centered T
  have hu : MarkerAlong F (free (coordinate C)).response := marker (centered_marker hm)
  refine Inverse.isolated (algebra (coordinate C)) (free_growth (coordinate_closed
    (centered_growth hg))) (free_includes _ (coordinate_includes C)) (hu.reads hf ?_)
      (free_jets _ (coordinate_jets (centered_jets hj)))
  intro a ha i
  rw [free_response,Observation.response,coordinate_lift C a ha]
  exact (C.controlled a).1 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
