module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single integer gap works for every depth exponent on the last template and all of its admissible legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {hν : IsFreeBoundaryState betaChi ν}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {r m j : ℕ}
    (l : Layout hν S p s e u)
    {c : κ → Label (l.R.val/32) (l.R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))

variable {y}

theorem Layout.tree_geometry (hw : Wall hν S p s l.R e c d l.A l.M l.C l.δ (width m^j))
    (hg : 64 ≤ l.R.val*l.A) (g : Template s e u y l.R l.A (width m) j c d)
    {k : ℕ} (hu : g.frame.ends.unit.val = ((width m:ℝ)^k)⁻¹)
    {α : ℝ} (hα : Geometry.Margin α g.book.inner g.book.outer)
    {ρ : Spacing} (hR : 64*ρ.val ≤ l.R.val) (hr : 64*ρ.val ≤ α) :
    ∀ᶠ G : ℕ in atTop, ∀ N ≥ 1,
      TreeJet.Adjust.Geometry g.frame g.book m G N (width m^j) l.R ρ α ∧ 16 ≤ (G:ℝ)*α := by
  have hp : 1 < (width m:ℝ) := g.frame.period_gt.trans_eq g.period
  have hb : g.book.unit.val ≤ 1 := hu.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ hp.le))
  have hl : 2*ρ.val ≤ α := (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) ρ.property.le).trans hr
  have hG : ∀ᶠ G : ℕ in atTop, 128 ≤ (G:ℝ)*ρ.val := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (128/ρ.val)] with G hG
    exact (div_le_iff₀ ρ.property).mp hG
  filter_upwards [hG,eventually_ge_atTop 8] with G hG h₀ N hN
  refine ⟨⟨g.period,g.ratio,by rw [g.protect]; linarith only [l.protect],
    by rw [g.protect]; exact hw.ready.ratio,hN,hb,by rw [g.protect]; exact hg,
    by linarith only [l.small],le_rfl,hR,hα,hl,hG,h₀⟩,?_⟩
  linarith only [hG,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) G)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
