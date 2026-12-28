module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit

/-! The physical return filters depend only on the two shift indices.
Changing the central mesh to a sparse realization keeps both filters
and all the normalized estimates unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle Priced)
open Reheat (profile)
open Collision.Ring (Gauge)
open scoped Topology

variable {P : FieldLaw 2} {D : ℝ} {ν : Path} {S : LatticeFamily}
  {z : UnitFn} {Γ : Gauge} {U : Tail} {q : Cycle}

theorem Origin.strict_normalized (ho : Origin D P) (hg : WindowGap D)
    (hi : 0 < profile P 1) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant (normalized P) e f < 0 := by
  obtain ⟨a,ha,hdef⟩ := hg.deficit
  have ht := ho.inWindow.strict_quartet (neg_pos.mp (ha.trans_le (hdef P ho.inWindow)))
  intro e he f hf
  rw [normalized,fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (by positivity) (ht e he f hf)

theorem Origin.selected_at (ho : Origin D P) (hg : WindowGap D)
    (hi : 0 < profile P 1) (hs : SampleAt ν S z (normalized P) Γ U)
    (hr : Γ.radial = fun r => (profile P 1)⁻¹ * profile P r)
    (hp : ∀ L : Filter ℝ, (∀ᶠ r in L, 0 < r) → Priced Γ L)
    (hd : Tendsto Γ.radial atTop (𝓝 0))
    (hw : let g := fun r => (profile P 1)⁻¹ * profile P r
          ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
            ReturnsWith U ν z (normalized P) g q.far) :
    SelectedAt ν S z (normalized P) Γ {q with main := U} := by
  dsimp only at hw
  rw [← hr] at hw
  exact ⟨hs,ho.strict_normalized hg hi,hw.1,hw.2,hp _ q.radial_pos,
    hp _ ((eventually_gt_atTop 0).filter_mono q.far_le),hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
