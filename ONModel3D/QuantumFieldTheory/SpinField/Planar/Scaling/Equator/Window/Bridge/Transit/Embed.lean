module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free.Induced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! Embed any finite free graph in a sufficiently large lattice box.
The occupation insertions retain their original normalization under
the zero extension of the radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge (freeGraph pairResponse pairResponse_eq)
open Current.Twist.Row.Aperture.Free (Induced Extension)
open Thermal.Ring.Patch (inclusion)

variable {V W E D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]
    {g : NonGaussian.Bridge.Graph V E} {G : NonGaussian.Bridge.Graph W D}
    {ι : V ↪ W} {κ : E ↪ D} {q : V → ℝ} {Q : W → ℝ}

theorem pair_map (h : Induced g G ι κ) (hq : Extension ι q Q) (a b x : V) :
    pairResponse g q a b x = pairResponse G Q (ι a) (ι b) (ι x) := by
  let f := XY.realTest (XY.evaluation a * XY.evaluation b / XY.evaluation x ^ 2) 1
  have hw := XY.continuous_angleWeight g.charge (g.weaken q) 1
  rw [pairResponse_eq,pairResponse_eq,hq.value,hq.value,hq.value,
    XY.fourier_eq,XY.fourier_eq,XY.angleAverage,XY.angleAverage,XY.partition,XY.partition,
    ← Thermal.Ring.Patch.integral_restrict ι (f.continuous.fun_mul hw),
    ← Thermal.Ring.Patch.integral_restrict ι hw]
  simp only [h.angle hq]
  rfl

theorem embedded {Λ Λ' : Finset Site} {β : ℝ} (hb : 0 ≤ β) (h : Λ ⊆ Λ') :
    Induced (freeGraph hb Λ) (freeGraph hb Λ') (inclusion h)
      (inclusion (XY.Current.internal_mono h)) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  rintro d ⟨u,hu⟩ ⟨v,hv⟩
  have he : d.val ∈ XY.Current.internalBonds Λ := by
    refine XY.Current.mem_internal.mpr ⟨?_,?_⟩
    · have h₁ : u.val = d.val.1 := congrArg Subtype.val hu
      exact h₁ ▸ u.property
    have h₂ : v.val = target d.val := congrArg Subtype.val hv
    exact h₂ ▸ v.property
  exact ⟨⟨d.val,he⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
