module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Menu
import Mathlib.Tactic.Positivity

/-! The assembled menu satisfies the normed decoder conditions with one spare exponential factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]


open Space (Decoder)

namespace Menu

variable (m : Menu d' s P G')

def decoder : Decoder d' s P G' where
  live := m.live
  K := m.key
  Y := m.combine
  π := m.π
  contract := m.contract
  packet t ht ha := by
    refine ⟨m.part t,m.measured t,(m.price t ht ha).trans ?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

omit [Fintype g.X] in
theorem reserve : r.Priced m.key (d'.decode ℂ G' m.combine) (s.α - 1) s.l := by
  intro t ht ha
  let L := d'.inject ℂ G' (t.biUnion r.site)
  have he : t.biUnion r.site ∈ d'.live := m.live.symm ▸ r.support t ht
  have hl : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (d'.inject_norm ℂ G' _ he x).le
  refine ⟨L.compContinuousMultilinearMap (m.part t),fun x => congrArg L (m.measured t x),?_⟩
  rw [sub_add_cancel]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (m.price t ht ha))

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
