module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Extra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The last template uses a freshly chosen exterior list and ratio. Select its actual margin and tree price before the frame cost. -/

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

theorem Layout.late_price (hm : 1 < width m) (hj : 0 < j)
    (hw : Wall hν S p s l.R e c d l.A l.M l.C l.δ (width m^j)) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      ∀ g : Template s e u y l.R l.A (width m) j c d,
      g.frame.ends.unit.val = ((width m:ℝ)^k)⁻¹ → g.frame.cost = T →
      ∃ α, Geometry.Margin α g.book.inner g.book.outer ∧
        ∃ ρ : Spacing, 64*ρ.val ≤ l.R.val ∧ 64*ρ.val ≤ α ∧
        ∃ D ≥ (1:ℝ), TreeJet.HeightBound hν ρ D ∧
        ∃ a : Arm.Rate, a.r = Flow.markPrice g.frame.ratio.val ∧
          a.C*(a.T+a.T) ≤ g.frame.cost ∧
          Nonempty (TreeJet.Setting ν g.book D l.M l.C
            (((width m^j:ℕ):ℝ)^(-(3+6*l.δ))) a) := by
  let B : ℝ := ((width m^j:ℕ):ℝ)
  have hb : 1 < B := by unfold B; exact_mod_cast one_lt_pow₀ hm hj.ne'
  have hp := one_pos.trans hb
  have hq : B^(-(3+6*l.δ)) < Flow.markPrice B :=
    (Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [l.positive.1] :
      -(3+6*l.δ) < -(3+4*l.δ))).trans_le hw.price
  have hs : Flow.markPrice B ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (inv_nonneg.mpr hp.le)
      (inv_le_one_of_one_le₀ hb.le))).trans (Real.exp_le_one_iff.mpr (by norm_num))
  let τ : Spacing := ⟨((width m:ℝ)^k)⁻¹,inv_pos.mpr
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)⟩
  let b (v : Spacing) : Flow.Mark.Book κ :=
    ⟨l.R.val/32,l.R.val/16,by linarith only [l.small],Δ,v,c,d⟩
  obtain ⟨α,hα⟩ := Geometry.margin (b τ).inner (b τ).outer
  let ρ : Spacing := ⟨min l.R.val α/64,div_pos (lt_min l.R.property hα.positive) (by norm_num)⟩
  have hr : 64*ρ.val = min l.R.val α := mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)
  obtain ⟨_,_,_,γ,C,_,h⟩ := Meet.Restart.Tagged.rate hν
  obtain ⟨D,hD,hz⟩ := TreeJet.Elevation.result hν ⟨γ,C,h⟩ ρ
  obtain ⟨a,ha,ht⟩ := TreeJet.setting hν (b τ) (A₀ := l.M) hD l.cost
    (Real.rpow_pos_of_pos hp _) hq hs
  filter_upwards [eventually_ge_atTop (a.C*(a.T+a.T))] with T hT g hu he
  have hbook : g.book = b τ := congrArg b (Subtype.ext hu : g.frame.ends.unit = τ)
  rw [hbook,g.ratio]
  exact ⟨α,hα,ρ,hr.trans_le (min_le_left ..),hr.trans_le (min_le_right ..),D,hD,hz,
    a,ha,hT.trans_eq he.symm,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
