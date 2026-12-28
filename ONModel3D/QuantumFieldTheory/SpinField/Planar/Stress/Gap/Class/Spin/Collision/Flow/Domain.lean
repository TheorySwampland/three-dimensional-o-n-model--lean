module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.TwoPoint

/-! Separation holds in a whole punctured neighborhood, even when
the spectator, displacement and reference time move independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial (inv_ne inv_continuousAt inv_twice)
open scoped Topology

structure Ready (u z : Point 2) (r t : ℝ) : Prop where
  direction : u ≠ 0
  spectator : z ≠ 0
  pole : raw u z r t ≠ 0
  distinct : path u z r t ≠ z

variable {u z : Point 2} {r t : ℝ} {α : Type} {l : Filter α}
    {U Z : α → Point 2} {R T : α → ℝ}

theorem Ready.injective (h : Ready u z r t) (ht : 0 < t) :
    Function.Injective (![path u z r t,0,z] : Config 2 3) :=
  Geometry.injective_three (smul_ne_zero ht.ne' (inv_ne h.pole)) h.distinct h.spectator.symm

theorem raw_limit (hu : u ≠ 0) (hz : z ≠ 0)
    (hU : Tendsto U l (𝓝 u)) (hZ : Tendsto Z l (𝓝 z))
    (hR : Tendsto R l (𝓝 r)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => raw (U i) (Z i) (R i) (T i)) l (𝓝 (raw u z r t)) :=
  ((inv_continuousAt hu).tendsto.comp hU).add
    ((hT.sub hR).smul ((inv_continuousAt hz).tendsto.comp hZ))

theorem Ready.path_limit (h : Ready u z r t)
    (hU : Tendsto U l (𝓝 u)) (hZ : Tendsto Z l (𝓝 z))
    (hR : Tendsto R l (𝓝 r)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => path (U i) (Z i) (R i) (T i)) l (𝓝 (path u z r t)) :=
  hT.smul ((inv_continuousAt h.pole).tendsto.comp
    (raw_limit h.direction h.spectator hU hZ hR hT))

theorem eventually_ready (hu : u ≠ 0) (hz : z ≠ 0)
    (hU : Tendsto U l (𝓝 u)) (hZ : Tendsto Z l (𝓝 z))
    (hR : Tendsto R l (𝓝 0)) (hT : Tendsto T l (𝓝 0)) :
    ∀ᶠ i in l, Ready (U i) (Z i) (R i) (T i) ∧
      size (inversion (Z i)) (shift (U i) (Z i) (R i) (T i)) ≤ size (inversion z) u + 1 := by
  have hr := raw_limit hu hz hU hZ hR hT
  rw [show raw u z 0 0 = inversion u by simp [raw]] at hr
  have hs : Tendsto (fun i => shift (U i) (Z i) (R i) (T i)) l (𝓝 u) := by
    simpa only [inv_twice,shift,Function.comp_def] using ((inv_continuousAt (inv_ne hu)).tendsto.comp hr)
  have hp : Tendsto (fun i => path (U i) (Z i) (R i) (T i)) l (𝓝 0) := by
    simpa only [zero_smul,path] using hT.smul hs
  have hc := (size_continuous.tendsto (inversion z,u)).comp
    (((inv_continuousAt hz).tendsto.comp hZ).prodMk_nhds hs)
  filter_upwards [hU.eventually_ne hu,hZ.eventually_ne hz,hr.eventually_ne (inv_ne hu),
    (hp.sub hZ).eventually_ne (sub_ne_zero.mpr hz.symm),
    hc.eventually_le_const (lt_add_one _)] with i hi hj hk hl hm
  exact ⟨⟨hi,hj,hk,sub_ne_zero.mp hl⟩,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
