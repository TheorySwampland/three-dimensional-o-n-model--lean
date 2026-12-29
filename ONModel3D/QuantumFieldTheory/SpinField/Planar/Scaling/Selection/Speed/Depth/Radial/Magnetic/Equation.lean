module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Response

/-! The finite Euler identities determine the prescribed formal reading on every stationary jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Equation

open Terminal Measured Selection.Valuation MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read evaluate evaluate_val arc_read read_kill residue_read)

variable {ι α : Type} [Fintype ι]
    {T : Observation ι α} {F : ι → MvPowerSeries ι ℝ} {p : α → MvPowerSeries ι ℝ}

/-- One prescribed table satisfies the actual measurement equation on every finite stationary quotient. -/
def OnQuotients (T : Observation ι α) (F : ι → MvPowerSeries ι ℝ)
    (p : α → MvPowerSeries ι ℝ) : Prop :=
  ∀ M n, n ≤ M → ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n,
    Measured.Equation T (Letter.Period.position ψ) (fun z => (ψ (read F M (p z))).val)

/-- Agreement holds for the given series, coefficient by coefficient along every stationary jet. -/
theorem agrees (h : OnQuotients T F p) (z : α) :
    Selection.Extension.Agrees (fun i => complexSeries ι (F i)) T z (complexSeries ι (p z)) := by
  intro b hb n hF
  let φ := (readJet n).comp b
  have hl : IsLocalHom φ := by
    have := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit b x (isUnit_of_map_unit (readJet n) _ hx)⟩
  have hf (i : ι) : φ (complexSeries ι (F i)) = 0 :=
    (reduction_zero _ _).mpr (hF i)
  let ψ := evaluate F n φ le_rfl hl hf
  have hv := (h n n le_rfl ψ).agrees (a := b) (evaluated_X le_rfl b hl hf) z
  have hread : (ψ (read F n (p z))).val = reduction n (b (complexSeries ι (p z))) := by
    rw [show ψ = evaluate F n φ le_rfl hl hf from rfl, evaluate_val, arc_read]
    rfl
  exact Selection.Linear.same_coeff (hv.trans hread) le_rfl

theorem jets (h : OnQuotients T F p) :
    Selection.Linear.JetReading (fun i => complexSeries ι (F i)) T :=
  fun z => ⟨complexSeries ι (p z), agrees h z⟩

/-- Ordinary seed values and the intrinsic Euler velocity supply the entire measured equation. -/
theorem of_euler (hseed : ∀ z, T.seed z = ((constantCoeff (p z) : ℝ) : ℂ))
    (he : ∀ M n, n ≤ M → ∀ (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (z : α),
      euler n (ψ (read F M (p z))).val =
        ∑ i, (euler n ∘ Letter.Period.position ψ) i *
          (ψ (read F M (p (T.shift z i)))).val) :
    OnQuotients T F p := by
  intro M n hn ψ z
  have hz (i : ι) : constantCoeff (F i) = 0 := by
    by_contra hne
    have hu : IsUnit (F i) :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
    have hp := hu.map (ψ.comp (read F M))
    rw [AlgHom.comp_apply, read_kill, map_zero] at hp
    exact not_isUnit_zero hp
  refine ⟨?_, ?_⟩
  · rw [Letter.Period.constant_project hz, residue_read, hseed]
  · simpa only [Function.comp_apply, mul_comm] using he M n hn ψ z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Equation
end
