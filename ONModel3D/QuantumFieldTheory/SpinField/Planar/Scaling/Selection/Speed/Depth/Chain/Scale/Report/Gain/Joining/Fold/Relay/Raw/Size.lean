module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Fit every fine and parent mark into one common exponential box at the selected stopping layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open Stress.Fixed.Construction.Mesh.Root
open QFTInfra.Foundation (radius)

theorem inserted (h : Layout.Zone m N j p R ρ τ r) :
    j^2 ≤ Layout.size m j := by
  have he := h.inserted
  have hp := h.placed.limit
  omega

theorem fits (h : Layout.Zone m N j p R ρ τ r) (w : Word)
    (hw : ∀ i, radius (w.outer i) ≤ 4) {a : Spacing} (ha : a.val ≤ r.val) :
    Lag.sites j (code τ a w) ⊆ Layout.domain m j := by
  refine union_subset (Critical.Cut.box_subset (inserted h)) ?_
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  rw [entry]
  let t := index τ a w i
  change point 0 a (w.outer t) ∈ box (Layout.size m j)
  apply mem_box_norm.mpr
  have hi := Layout.point_upper 0 a (w.outer t)
  rw [sub_zero] at hi
  have he := mul_le_mul ha ((Collision.norm_le_radius _).trans (hw t))
    (norm_nonneg _) r.property.le
  linarith only [hi,he,h.large_radius,h.upper,norm_nonneg p]

theorem both (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (w : (b.outer z).support) :
    let a := Layout.level F.ratio r i
    Lag.sites j (code b.unit a w.val.val) ⊆ Layout.domain m j ∧
    Lag.sites j (code b.unit (Restore.Terminal.parent m a) w.val.val) ⊆ Layout.domain m j := by
  intro a
  have ht := h.plan.zone i hi
  have hw := fun l => (Flow.Pattern.inverted_high w.val l).2.le
  refine ⟨fits ht w.val.val hw le_rfl,fits ht w.val.val hw ?_⟩
  exact div_le_self a.property.le (Nat.one_le_cast.mpr ht.base.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
