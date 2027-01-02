module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Inclusion

/-! The physical centers and reference lengths are moved together. Ordinary diagrams retain the old alphabet, while a translated template uses only the additional letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)

def Route (F : Frame κ) (z : Point 2) (a : ℤ)
    (L L' : Space Direction →ₗ[Direction] Direction)
    (O O' : Multiset Leg → Prop) (P : ℕ) : Prop :=
  ∀ w : Multiset Leg, Mixed O' P w →
    let v := w.map (placeLeg (z,F.tone a))
    Mixed O P v ∧ L' (w.map (token Direction)).prod = L (v.map (token Direction)).prod

theorem ordinary (F : Frame κ) (L : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Leg → Prop) (P : ℕ) : Route F 0 0 L L O O P := by
  intro w hw v
  have he : v = w := by
    refine (Multiset.map_congr (g := id) rfl fun q _ => ?_).trans (Multiset.map_id _)
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
    · change (0:Point 2) + F.period^(0:ℤ) • q.1 = _
      rw [zpow_zero,one_smul,zero_add]
      rfl
    change F.period^(0:ℤ) * q.2.1.val = _
    rw [zpow_zero,one_mul]
    rfl
  rw [he]
  exact ⟨hw,rfl⟩

theorem moved (F : Frame κ) (L : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Leg → Prop) (P : ℕ) (z : Point 2) (a : ℤ) :
    Route F z a L (L.comp (affine Direction (z,F.tone a)).toLinearMap)
      O (fun _ => False) P := by
  intro w hw v
  obtain ⟨x,y,hx,hy,he⟩ := hw
  have hx' : x = 0 := hx.resolve_left id
  rw [hx',zero_add] at he
  refine ⟨⟨0,v,Or.inr rfl,?_,(zero_add _).symm⟩,?_⟩
  · unfold v
    rw [Multiset.card_map,he]
    exact hy
  change L (affine Direction (z,F.tone a) _) = _
  rw [map_multiset_prod,Multiset.map_map]
  unfold v
  rw [Multiset.map_map]
  exact congrArg L (congrArg Multiset.prod (Multiset.map_congr rfl fun q _ => affine_token _ _ q))

theorem shift_unit (F : Frame κ) (z : Point 2) (v : Flow.Family) (a : ℤ) (q : Leg) :
    placeLeg (z,F.tone a) (resizeLeg (unit F v) q) =
      Limb.shift z (resizeLeg (Flow.step F.period F.period_pos
        (Flow.period F.ratio.val F.period v + a)) q) := by
  let i := Flow.period F.ratio.val F.period v
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change z + F.period^a • F.period^i • q.1 = z + F.period^(i+a) • q.1
    rw [smul_smul,zpow_add₀ F.period_pos.ne',mul_comm]
  change F.period^a * (F.period^i * q.2.1.val) = F.period^(i+a) * q.2.1.val
  rw [← mul_assoc,zpow_add₀ F.period_pos.ne',mul_comm (F.period^a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
