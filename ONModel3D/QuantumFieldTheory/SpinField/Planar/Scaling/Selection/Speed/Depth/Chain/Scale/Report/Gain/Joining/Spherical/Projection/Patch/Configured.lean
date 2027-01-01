module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the graph price above the physical readout constant.
The area loss, base ratio and native unit are unchanged. This
cost choice applies to every sample of the same measured family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


open Network.Flow.Mark (Book)

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {A Δ : ℝ}

structure Configured (M : Model F) (K : ℝ) (t : Spacing)
    (l : Grade.Gain F o) (book : Book κ) (η : Wide) (C A Δ : ℝ) : Prop where
  ready : Ready M K t
  size : K = 4*M.radius
  geometry : Arm.Geometry M K
  price : Arm.Conditions M (l.a*F.ratio.val^3)
  station : ∀ (p : Grade.Sample l book η C A Δ) {ι : Type} (u : ι → Space) (x : ι)
    (h : Anchor (u x)), ∃ L : Station M u x (sizeFee F book η C M),
      L.read = Mixed.Magnetic.localAt p h.pole

set_option maxHeartbeats 800000 in
theorem configure (l : Grade.Gain F o) (book : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = book.ends) (hb : book.hi ≤ 1/12)
    (hl : 6 ≤ F.long) (hk : 16 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hs : ε*Arm.width F (K/4) ≤ 1) (hη : η.val ≤ 1)
    (hw : η.val*Mixed.Pocket.surface (Mixed.Magnetic.width F book) ≤ ε) :
    ∃ (M : Model F) (t : Spacing), M.loss = ε ∧ M.guard = 16*(F.protect*F.period) ∧
      Configured M K t l book η C A Δ := by
  obtain ⟨D,_,hD⟩ := measured l book η C A Δ hf he
  have ha := zero_lt_one.trans_le l.one
  let M₀ := Arm.setup hf hk (le_refl (1:ℝ)) hε ha
  let L := max 1 (scalarFee l book η C Δ D M₀)
  have hL : 1 ≤ L := le_max_left ..
  let M := Arm.setup hf hk hL hε ha
  obtain ⟨t,ht⟩ := tiny M hf
  have hg : Arm.Geometry M K := Arm.geometry hf hk hL hε ha hl
  have hr : K = 4*M.radius := by change K = 4*(K/4); ring
  refine ⟨M,t,rfl,rfl,⟨hf,small he hb,ht,hg.pos,hr.le⟩,hr,hg,Arm.conditions hf hk hL hε ha hs,
    hD M (one_le_two.trans (by linarith only [hg.large])) ?_ ?_ hw⟩
  · exact le_max_right (1:ℝ) (scalarFee l book η C Δ D M₀)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hη)
    (div_pos (markPrice_pos F.ratio.property) ha).le

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
