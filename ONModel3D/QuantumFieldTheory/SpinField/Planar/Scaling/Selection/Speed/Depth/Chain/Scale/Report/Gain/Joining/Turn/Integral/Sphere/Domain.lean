module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk

/-! The halo and far domains are concentric at the template origin. Every insertion on either domain satisfies the avoidance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Network.Flow.Frame (unit)
open Room (Avoids Region)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {i j : Fin F.ends.count}
    {n : ℕ} {c b : Fin 2} {y : Point 2}
    (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T F.bound)

theorem shell (R : Rigid) (hz : R.point 0 = 0) (y : Point 2) :
    ((F.sample T i c,n),y) ∈ F.shells T ↔ ((F.sample T j b,n),R.point y) ∈ F.shells T := by
  have he := R.gap y 0
  rw [hz] at he
  simp only [Frame.shells,Set.mem_ofPred_eq,Frame.sample,Frame.unit,he]

theorem beyond (R : Rigid) (hz : R.point 0 = 0) (y : Point 2) :
    ((unit,n),y) ∈ F.beyond T id 1 ↔ ((unit,n),R.point y) ∈ F.beyond T id 1 := by
  have he := R.gap y 0
  rw [hz] at he
  simp only [Frame.beyond,Set.mem_ofPred_eq,id_eq,Frame.unit,he]

include hp hf ha

theorem inside (i : Fin F.ends.count) (c : Fin 2) (n : ℕ) :
    Region F T F.bound (F.pointChain T i c n) (F.pointChain T i c n)
      {y | ((F.sample T i c,n),y) ∈ F.shells T} 1 :=
  ha.halo hf hp (ha.margins.sample hf hp i c) c n

theorem inside_avoids (hy : ((F.sample T i c,n),y) ∈ F.shells T) :
    Avoids F T (F.pointChain T i c n) y := by
  have h := ha.margins.sample hf hp i c
  have hc := ha.margins.contact hf (w := (F.sample T i c).1)
    (q := (F.sample T i c).2.1) (d₀ := c) (n := n) hy
  change Avoids F T (F.husk T (((F.sample T i c).1,(F.sample T i c).2.1,c),n)) y
  rw [ha.margins.husk_eq]
  exact hc.avoids hf h n c

theorem outside (i : Fin F.ends.count) (n : ℕ) :
    Region F T F.bound (F.core' i (unit,n)) (pad (F.core' i (unit,n)) unit)
      {y | ((unit,n),y) ∈ F.beyond T id 1} 1 :=
  ha.core_region hf hp (q := unit) ⟨0,(zpow_zero _).symm⟩ i n

theorem outside_avoids (i : Fin F.ends.count) (hy : ((unit,n),y) ∈ F.beyond T id 1) :
    Avoids F T (F.core' i (unit,n)) y := by
  have hc := Room.core_enclosure hf hp (q := unit) ⟨0,(zpow_zero _).symm⟩ i
  exact (Room.beyond_one hy).avoids ha.margins hf (hc.local_at hf n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
