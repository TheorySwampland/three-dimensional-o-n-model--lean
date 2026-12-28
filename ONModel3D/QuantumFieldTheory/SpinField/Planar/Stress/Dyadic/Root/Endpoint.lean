module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height

/-! Read the pure-color table against the canonical net coordinates.
This identification holds before integrating over offsets, orientations
or private heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law)

def design (b : Bool) (ω : Sample) : Grid.Table (Grid.Net.Index N.k (N.depth b)) :=
  Grid.Net.table W ν (Grid.heights N.k N.D) N.k (N.length b) (N.depth b) (publicPlan b ω)

theorem channel_eq (ω : Sample) (i : Label) (hi : N.anchor ω i = 0)
    (j : Site) (b : Option Posterior.Axis) (a : Fin 2) :
    N.readChannel W ν ω i (localTag i j) b a =
      W.channel ν (Grid.Net.reach (N.length i.1) (N.depth i.1)) N.k
        (N.length i.1) (N.record i.1 (ω,i)).1 (N.height (N.record i.1 (ω,i)) (i.1,j))
        (Grid.Net.center N.k (N.length i.1) (side (N.record i.1 (ω,i)) i.1).1.1
          (N.record i.1 (ω,i)).1 j) b a := by
  obtain ⟨c,l⟩ := i
  rw [readChannel, N.relative_center, hi, map_zero, sub_zero, N.reach_eq]
  simp only [record_group,record_height,record_offset]
  rfl

theorem pure_read {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν)
    (p : Part) (ω : Sample) (i : Label) (hi : N.anchor ω i = 0) :
    N.read W ν p ω i (N.pure ω i) = Grid.centered ν
      (Grid.root ν (N.depth i.1) p (N.design W ν i.1 (N.record i.1 (ω,i)))) := by
  let T := N.design W ν i.1 (N.record i.1 (ω,i))
  let U := N.table W ν ω i (N.pure ω i) (N.pure_self ω i)
  let e := N.pureEquiv ω i
  have hr : U.root = e T.root := by
    apply Subtype.ext
    change i = localTag i 0
    exact Prod.ext rfl (add_zero i.2).symm
  have hp (j : Grid.Net.Index N.k (N.depth i.1)) : U.pos (e j) = T.pos j := by
    change (N.length i.1)⁻¹ • (N.point ω (localTag i j.val) - N.point ω i) =
      Grid.turn (N.record i.1 (ω,i)).1 (Grid.Net.relative N.k j.val)
    rw [point_localTag,inv_smul_smul₀ (N.length_pos _).ne',record_group]
  have hs (j : Grid.Net.Index N.k (N.depth i.1)) (a : Fin 2) (τ : SpinConfiguration 2) :
      U.signal (e j,a) (moveSpin 0 τ) = T.signal (j,a) τ := by
    rw [move_zero]
    exact congrFun (N.channel_eq W ν ω i hi j none a) τ
  have hv (j : Grid.Net.Index N.k (N.depth i.1)) (b : Posterior.Axis)
      (a : Fin 2) (τ : SpinConfiguration 2) :
      U.velocity (e j) b a (moveSpin 0 τ) = T.velocity j b a τ := by
    change N.factor i (localTag i j) b *
      N.readChannel W ν ω i (localTag i j) (some b) a (moveSpin 0 τ) = _
    rw [move_zero, N.factor_same (i := i) (j := localTag i j) rfl,one_mul]
    exact congrFun (N.channel_eq W ν ω i hi j (some b) a) τ
  funext σ
  rw [read, dite_eq_left (N.pure_self ω i),hi]
  exact Posterior.centered_translate hν 0 e hr hp hs hv (N.depth i.1) p σ

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
