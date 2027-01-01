module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial

/-! The ideal defining the analytic table gives equality at all
stationary jets, by lifting each real jet to a local complex arc. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Letter.Period Magnetic.Germ
open Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_kill)
open Terminal Selection.Valuation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {P : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}

theorem force_sample (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hI : complexSeries ι P - scalar f ∈ forceIdeal (fun i => complexSeries ι (Z i))) (M : ℕ) :
    sample Z M f = reduce Z M P := by
  apply Separated.ext
  intro n hn ψ
  obtain ⟨a,ha,he⟩ := Cotangent.lift ψ hz hn
  let φ := (readJet n).comp a
  have hl : IsLocalHom φ := by
    have := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  have hf (i) : φ (complexSeries ι (Z i)) = 0 := by
    change reduction n (a (complexSeries ι (Z i))) = 0
    rw [he,read_kill,map_zero]
    rfl
  have h := dependent_iff_jets.mp (mem_forceIdeal.mp hI) n φ hl hf
  rw [map_sub,sub_eq_zero] at h
  apply Subtype.ext
  change (ψ (read Z M (formal f))).val = (ψ (read Z M P)).val
  exact (he _).symm.trans (h.symm.trans (he P))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
