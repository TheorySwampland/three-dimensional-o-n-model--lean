module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Arc

/-! The emitted table has analytic dependence in the norm of bounded
measurable functions. At the origin it gives the original seed at
every label, including labels outside sets of full measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Terminal Selection.Projection Extension MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant scalar scalar_zero)

variable {ι α δ Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α} {O : Observation ι δ}
    {z : Ω → α} {P : Ω → MvPowerSeries ι ℝ}

theorem observed_seed {u : α} {f : (ι → ℝ) → ℝ} (hz : ∀ i, constantCoeff (F i) = 0)
    (h : Agrees (fun i => complexSeries ι (F i)) T u (scalar f)) :
    T.seed u = (f 0 : ℂ) := by
  let a := Branch.line (0 : ι → ℂ)
  have ha : IsLocalHom a := Branch.line_local _
  have hf (i : ι) (l : ℕ) (hl : l ≤ 0) :
      PowerSeries.coeff l (a (complexSeries ι (F i))) = 0 := by
    rw [Nat.eq_zero_of_le_zero hl,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Residue.Fixed.constant ha,complexSeries_constant,hz,Complex.ofReal_zero]
  have e := h a ha 0 hf
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (T.controlled a).1,Residue.Fixed.constant ha,scalar_zero] at e

theorem emit_table (h : Bounded T z (fun _ => 1))
    (hm : ∀ w : List ι, Measurable fun t => T.seed (w.foldl T.shift (z t)))
    (hj : Linear.JetReading (fun i => complexSeries ι (F i)) T)
    (hO : Discrete F O) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (hg : Branch.Growth O)
    (hp : ∀ t, Agrees (fun i => complexSeries ι (F i)) T (z t) (complexSeries ι (P t))) :
    ∃ Z : (ι → ℝ) → Network.Table.Map Ω, AnalyticAt ℝ Z 0 ∧
      (∀ t, (Z 0 t : ℂ) = T.seed (z t)) ∧
      ∀ t, complexSeries ι (P t) - scalar (fun x => Z x t) ∈
        forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨C,hC,D,hD,q,hq,hi,hu⟩ :=
    measurable_box h hm hj hO hz hd hg (P := fun t => complexSeries ι (P t)) hp
  obtain ⟨r,hr,B,hB,hb⟩ := Extension.bound hC hD hu
  obtain ⟨Z,hZ,he⟩ := Magnetic.assemble hq hr hB hb
  have hI (t) : complexSeries ι (P t) - scalar (fun x => Z x t) ∈
      forceIdeal (fun i => complexSeries ι (F i)) := by
    have hx := realSeries_mem_forceIdeal (hi t)
    rwa [map_sub,Extension.real_complex,← he] at hx
  exact ⟨Z,hZ,fun t => (observed_seed hz ((hp t).congr (hI t))).symm,hI⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
