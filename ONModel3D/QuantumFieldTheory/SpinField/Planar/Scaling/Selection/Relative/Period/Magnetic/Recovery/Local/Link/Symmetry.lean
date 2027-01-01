module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Motion


/-! Both affine and signed motion preserve the number of marks. This cancels the high price factor in the actual printed chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}

local notation "J" => Jet ℂ n
local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


variable {h : Room F q η γ} (S : Sheet hn ψ h o y)

namespace Sheet


open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (marks_motion)
open Initial.Place (Valid)
open Mark.Orbit (permute polarity)

theorem unscale {k : ℕ} {a b : J} (he : (S.rate⁻¹)^k • a = (S.rate⁻¹)^k • b) :
    a = b :=
  by
    have ht : (S.rate⁻¹)^k • (a-b) = 0 := by rw [smul_sub,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left
      (pow_ne_zero _ (inv_ne_zero (zero_lt_one.trans_le S.strong).ne')))

include S in
theorem invariant : Initial.Place.Invariant F (Full.printed ψ η o y) := by
  intro p v w hv hw he
  have hh := Initial.Place.invariant h.fit S.similar S.printed p v w hv hw he
  rw [marks_motion h.fit p hv hw he] at hh
  exact S.unscale hh

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem bounded {w : Family} (hw : Valid F w) :
    ∃ u, Flow.Slot.ValidLocal F u w := by
  let f := fun i => ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val
  obtain ⟨r,hr⟩ := (Set.finite_range f).bddAbove
  exact ⟨r+1,hw.1,hw.2,fun i => (hr (Set.mem_range_self i)).trans_lt (lt_add_one _)⟩

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem count_permute (g : Signed (Fin 2)) (w : Family) : count (permute g w).2 = count w.2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Mark.Orbit.changeItem g (w.2 i)).marks = _
  cases w.2 i <;> rfl

include S in
theorem signed (g : Signed (Fin 2)) (w : Family) (hw : Valid F w) :
    polarity g w • Full.printed ψ η o y (permute g w) = Full.printed ψ η o y w := by
  obtain ⟨u,hu⟩ := bounded hw
  have hp := Mark.Orbit.valid g hu
  have ht := S.book.state_eq S.form S.dual S.printed hw.1 hw.2
  have ht' := S.book.state_eq S.form S.dual S.printed hp.1 hp.2.1
  rw [count_permute] at ht'
  have hs := Mark.Book.sign_state h.fit hu S.eq S.inverse S.similar S.stable (S.keeps g)
  rw [← S.keeps g _,hs,map_smul,smul_eq_mul,← ht',← Algebra.smul_def,smul_comm] at ht
  exact S.unscale ht.symm

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
