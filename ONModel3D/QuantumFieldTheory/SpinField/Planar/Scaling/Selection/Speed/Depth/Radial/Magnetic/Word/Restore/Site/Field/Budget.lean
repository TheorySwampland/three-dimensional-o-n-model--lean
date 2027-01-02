module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Budget
import Mathlib.Tactic.Linarith

/-! Fix the budget and reciprocal-amplitude bound before any multiball
estimate. These choices are independent of the moving field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Joining
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A : Type} [Fintype A] {ψ : RealTest} {p σ L lo hi : ℝ}

open Product (Markov physical)
open Critical.Interaction (Kernel UnitTwoPoint)
open Meet.Calibration (Ratio)
open QFTInfra.Foundation (Point)
variable {μ Q : FieldLaw 2} {W : Reader (A × Tag.Bits)} {δ : ℝ}

theorem budget_enlarge {M N : ℝ} (h : Budget μ W δ M) (hM : 0 ≤ M) (hm : M ≤ N) :
    Budget μ W δ N :=
  fun x y r i R hr hy => Meet.Calibration.enlarge (h x y r i R hr hy) hM hm

theorem uniform_budget (hψ : Pack.Probe Q ψ) (hp : p ≤ 1) (hσ : 0 < σ)
    (hL : 0 < L) (hl : 0 < lo) (hh : 0 < hi) :
    ∃ R ≥ (0:ℝ), ∃ M ≥ (1:ℝ), ∃ E > (0:ℝ),
      ∀ {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Kernel 2} {δ : ℝ} {G : Reference.Source},
        Spherical.Data μ k δ → Reference.Generates G μ → UnitTwoPoint k δ →
        0 < δ → δ+σ ≤ p → (∃ a ∈ Set.Icc lo hi, Gap μ W δ ψ a p L) →
        ∃ ℓ > (0:ℝ), 2/ℓ ≤ E ∧ Close μ W δ ψ ℓ σ R ∧ Budget μ W δ M := by
  let l := lo * probeMass ψ
  let u := hi * probeMass ψ
  let R := 32*L/l
  have hm := probeMass_pos hψ
  have hl' : 0 < l := mul_pos hl hm
  have hu' : 0 < u := mul_pos hh hm
  have hr : 0 ≤ R := (div_pos (mul_pos (by norm_num) hL) hl').le
  refine ⟨R,hr,max 1 (u*(R+52)),le_max_left ..,2/l,by positivity,?_⟩
  intro μ W k δ G s hg hu hd hd' ha
  obtain ⟨a,ha,h⟩ := ha
  obtain ⟨ℓ,hℓ,hb,ht⟩ := calibrated s hg hu hψ hd.le hσ hd' hp hL hl ha h
  exact ⟨ℓ,hl'.trans_le hℓ.1,div_le_div_of_nonneg_left (by norm_num) hl' hℓ.1,
    hb,budget_enlarge ht (mul_nonneg hu'.le (add_nonneg hr (by norm_num))) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
