module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Recording

/-! # Finite tables at real mesh width

The offset of a cell is bounded in lattice units and vanishes after
rescaling. The translated source survives as the common physical root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Stress Stress.Shear.Net.Law
open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

open Limit (Key Motion vector color spin tests probe_motion)

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M : ℝ) (a : Spacing) (t : Grid.Net.Public H) (u : Response.Test)

def cellTests (ν : Grid.Law) (z : Spacing → Spacing) (e : Spacing) (ℓ : ℝ) (v : Site) :
    Key (Grid.Net.Index k M) → RealTest
  | .inl (i,b,_) => sensorTest W k hk t.2.1 (H.height t.2.2 i) b a ν z e ℓ
      (Grid.Net.center k ℓ t.1 t.2.1 i + Grid.embed v)
  | .inr j => ![Response.Cell.probe u.left u.compact_left e.val,
      Response.Cell.probe u.right u.compact_right e.val] j

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {M}

theorem cellTests_eq (hS : IsRawField S) (hl : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    {e : Spacing} {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (he : e.val * ℓ = a.val)
    (v : Site) (σ : SpinConfiguration 2) :
    vector color (cellTests W H k hk M a t u ν z e ℓ v)
      ((z e).val • S e σ) =
      spin (Grid.Net.table W ν H k ℓ M t) z e u v σ := by
  have hc (i : Grid.Net.Index k M) (b : Option Axis) (j : Fin 2) :=
    channel_raw W k hk t.2.1 (H.height t.2.2 i) b a hS ν z he
      (Grid.Net.center k ℓ t.1 t.2.1 i) v j
      (fun y => Grid.Net.weight_mem W ν hl hℓ hM t.1 t.2.1 i _ b (v := y)) σ
  funext y
  rcases y with ⟨i,_ | b,j⟩ | j
  · exact (hc i none j).symm
  · exact (hc i (some b) j).symm
  · fin_cases j
    · exact (Response.Cell.signal_raw hS z _ _ u.compact_left σ).symm
    · exact (Response.Cell.signal_raw hS z _ _ u.compact_right σ).symm

theorem tests_motion {e : ℕ → Spacing} {ℓ : ℕ → ℝ}
    {v : ℕ → Site} {x : Point 2} {c Δ : ℝ} (he : Vanishing e)
    (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = a.val)
    (hc : Tendsto (fun j => conversion ν z (e j) (ℓ j)) atTop (𝓝 (c * a.val^(Δ-3))))
    (hv : Tendsto (fun j => position (e j) (v j)) atTop (𝓝 x))
    (y : Key (Grid.Net.Index k M)) :
    Motion (fun j => cellTests W H k hk M a t u ν z (e j) (ℓ j) (v j) y)
      (tests W H k hk M Δ a t u c x y) := by
  rcases y with ⟨i,b,j⟩ | j
  · apply sensor_motion W k hk t.2.1 (H.height t.2.2 i) b a he hc
    have ho := he.smul_const (Root.offset t.1)
    rw [zero_smul] at ho
    have hz := hv.add (ho.add (tendsto_const_nhds
      (x := a.val • Grid.turn t.2.1 (Grid.Net.relative k i))))
    rw [zero_add] at hz
    refine hz.congr' ?_
    filter_upwards [hℓ] with j hj
    dsimp only [Function.comp_apply,Grid.Net.center]
    rw [show position (e j) (v j) =
      (e j).val • Grid.embed (v j) by rfl]
    rw [smul_add,smul_add,smul_smul,hj,add_comm _ ((e j).val • Grid.embed (v j))]
  · fin_cases j
    · exact probe_motion u.compact_left he
    · exact probe_motion u.compact_right he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
end
