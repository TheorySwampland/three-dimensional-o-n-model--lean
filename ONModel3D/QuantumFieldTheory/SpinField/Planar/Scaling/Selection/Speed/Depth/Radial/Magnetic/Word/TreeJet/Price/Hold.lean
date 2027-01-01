module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Price.Extra


import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reserve the fixed sensor room using only the support of each template. The short unit can be chosen afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label averaged)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))


variable {s e u} {hν : IsFreeBoundaryState betaChi ν}



def Layout.Held (l : Layout hν S p s e u) (P : Spacing → ℝ → Prop) :=
  let b := l.jetBook l.first.frame.ends.unit
  ∃ α : ℝ, Geometry.Margin α b.inner b.outer ∧
    ∃ ρ : Spacing, 64*ρ.val ≤ l.R.val ∧ 64*ρ.val ≤ α ∧
    ∃ D ≥ (1:ℝ), P ρ D ∧ l.TreePrice D

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
private theorem scaled (b : Flow.Mark.Book κ) {α : ℝ} (h : Geometry.Margin α b.left b.right) :
    Geometry.Margin α b.inner b.outer :=
  ⟨h.positive,h.small,h.inner,h.outer⟩

theorem Layout.hold (l : Layout hν S p s e u) {P : Spacing → ℝ → Prop}
    (hp : ∀ ρ, ∃ D ≥ (1:ℝ), P ρ D) :
    l.Allows (fun a => a.Held P) := by
  obtain ⟨α,ha⟩ := Geometry.margin (averaged s.system s.orthogonal e l.c)
    (averaged s.system s.orthogonal e l.d)
  let ρ : Spacing := ⟨min l.R.val α / 64,div_pos (lt_min l.R.property ha.positive) (by norm_num)⟩
  have hr : 64*ρ.val = min l.R.val α := mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)
  obtain ⟨D,hD,hd⟩ := hp ρ
  filter_upwards [l.treejet hD] with k hk
  filter_upwards [hk] with T ht f hm hT hs
  exact ⟨α,scaled _ ha,ρ,hr.trans_le (min_le_left ..),
    hr.trans_le (min_le_right ..),D,hD,hd,ht f hm hT hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
