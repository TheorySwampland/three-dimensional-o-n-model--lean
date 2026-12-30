module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree

/-! A common real reading on each separated quotient gives the
representatives for all complex stationary jets. A prescribed series
is recovered whenever it gives the same separated readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Terminal Measured Selection.Valuation MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read evaluate evaluate_val arc_read)
open Separated (along speed)

variable {ι α : Type} [Fintype ι]
    {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}
    {v : ∀ M : ℕ, α → Separated.Quotient F M}

def Tracks (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α)
    (v : ∀ M : ℕ, α → Separated.Quotient F M) : Prop :=
  ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
    Measured.Equation T (position ψ) (fun z => along hn ψ (v M z))

theorem tracks_of_euler (hz : ∀ i, constantCoeff (F i) = 0)
    (hs : ∀ M z, Complex.ofReal (Separated.residue hz (v M z)) = T.seed z)
    (he : ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) z,
      euler n (along hn ψ (v M z)) = ∑ i, along hn ψ (v M (T.shift z i)) * speed ψ i) :
    Tracks F T v := by
  intro M n hn ψ z
  refine ⟨?_,he M n hn ψ z⟩
  obtain ⟨x,hx⟩ := Separated.project_surjective F M (v M z)
  change Jet.constant ℂ n (along hn ψ (v M z)) = _
  rw [← hs,← hx,Separated.residue_project]
  exact constant_project hz ψ x

theorem Tracks.jets (h : Tracks F T v) :
    Linear.JetReading (fun i => complexSeries ι (F i)) T := by
  apply QuotientReading.jets
  intro z M
  obtain ⟨x,hx⟩ := Separated.project_surjective F M (v M z)
  refine ⟨M,le_rfl,x,0,fun n hn a _ hl hf => ?_⟩
  let ψ := evaluate F M _ hn hl hf
  have he := (h M n hn ψ).agrees (a := a) (evaluated_X hn a hl hf) z
  rw [he,← hx,map_zero,mul_zero,add_zero]
  rfl

theorem Tracks.agrees (h : Tracks F T v) {z : α} {p : MvPowerSeries ι ℝ}
    (hp : ∀ M, v M z = Separated.project F M (read F M p)) :
    Extension.Agrees (fun i => complexSeries ι (F i)) T z (complexSeries ι p) := by
  intro a ha n hF
  let φ := (readJet n).comp a
  have hl : IsLocalHom φ := by
    have := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
  have hf (i : ι) : φ (complexSeries ι (F i)) = 0 := (reduction_zero _ _).mpr (hF i)
  let ψ := evaluate F n φ le_rfl hl hf
  have he := (h n n le_rfl ψ).agrees (a := a) (evaluated_X le_rfl a hl hf) z
  rw [hp] at he
  have hv : (ψ (read F n p)).val = reduction n (a (complexSeries ι p)) := by
    rw [show ψ = evaluate F n φ le_rfl hl hf from rfl,evaluate_val,arc_read]
    rfl
  exact Linear.same_coeff (he.trans hv) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
