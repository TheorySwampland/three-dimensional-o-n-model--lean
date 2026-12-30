module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Potentials
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Reverse

/-! The centred averaged readings have common moments in free cubes
along every geometric chain. Diverging records would force a smooth
sum to have a variance simultaneously large and small. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter MeasureTheory NonGaussian Critical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}

/-- All second heights are bounded on the given chain. -/
theorem height_bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) (b L : ℕ) (hb : 0 < b) :
    ∃ B : ℝ, ∀ j, height ν 2 (Chain.radius b L j) ≤ B := by
  by_contra! hu
  obtain ⟨Q,hQ,l,j,D,M,h,ha⟩ := exists_peak hν hS hp hs hb L hu
  obtain ⟨η,hη,hupper⟩ := sequence_square hν hS hp
  obtain ⟨A,fa,ma,sa,na,Δ,m,v,hv,hm,hseq⟩ := h.realize hν hS hp hw hQ hb ha hη
  obtain ⟨ε,hε,hlower⟩ := blurred_lower hν (M 4)
  obtain ⟨t,ht⟩ := ((Chain.radius_top hm 0).eventually (hupper hQ v hv M ε hε)).exists
  obtain ⟨κ,δ,R,q,P,hseq,hδ,hend⟩ := hseq t
  obtain ⟨D₀,hD₀⟩ := hlower (Chain.radius m 0 t)
  obtain ⟨i,hi,hr,hd,h₂,h₄⟩ := ((ht hseq hδ).and ((hseq.scale.eventually hD₀).and
    ((h.size.eventually_ge_atTop D₀).and hend))).exists
  exact (not_lt_of_ge hi) (hr _ hd h₂ h₄)

/-- Uniform moments of all orders of the zero-field readings. -/
theorem zero_field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hs : Pinned.Sealed ν) (b L : ℕ) (hb : 0 < b) :
    Steady ν b L := by
  obtain ⟨B,hB⟩ := height_bounded hν hS hp hw hs b L hb
  intro k
  by_cases hk : k = 0
  · subst k
    refine ⟨1,fun j => ?_⟩
    simp
  obtain ⟨C,_,hC⟩ := compare hν hs hb L k
  refine ⟨(C * max 1 B)^k,fun j => ?_⟩
  have h₁ := hC j (max 1 B) (le_max_left _ _) (fun i _ => (hB i).trans (le_max_right _ _)) j le_rfl
  have h₂ := pow_le_pow_left₀ (show 0 ≤ height ν k (Chain.radius b L j) from lpNorm_nonneg) h₁ k
  rw [height_power ν (Nat.pos_of_ne_zero hk),cellLaw,← Pinned.cellLaw_eq] at h₂
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
