module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
public import ONModel3D.StatisticalMechanics.CenterPlane.Pin
public import Mathlib.Analysis.InnerProductSpace.Dual
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! Single-site vector readings in center-plane/diamond.md, lines 38–50
and 70–79. A continuous linear functional determines a vector by its
values on all probes at the chosen site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open scoped InnerProductSpace

variable {N : ℕ+}

def siteRead (N : ℕ+) (y : Site) : C(Spin N, ℝ) →L[ℝ] C(SpinConfiguration N, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun σ => σ y, continuous_apply y⟩

theorem siteRead_apply (y : Site) (F : C(Spin N, ℝ)) (σ : SpinConfiguration N) :
    siteRead N y F σ = F (σ y) := rfl

def siteProbe (N : ℕ+) (y : Site) : SpinSpace N →L[ℝ] C(SpinConfiguration N, ℝ) where
  toFun u := siteRead N y (probe u)
  map_add' u v := by rw [probe_add, map_add]
  map_smul' r u := by rw [probe_smul, map_smul, RingHom.id_apply]
  cont := (siteRead N y).continuous.comp (continuous_probe N)

theorem siteRead_probe (y : Site) (u : SpinSpace N) :
    siteRead N y (probe u) = siteProbe N y u := rfl

theorem siteProbe_apply (y : Site) (u : SpinSpace N) (σ : SpinConfiguration N) :
    siteProbe N y u σ = ⟪u, (σ y).val⟫_ℝ := rfl

def vector (L : C(SpinConfiguration N, ℝ) →L[ℝ] ℝ) (y : Site) : SpinSpace N :=
  (InnerProductSpace.toDual ℝ (SpinSpace N)).symm (L.comp (siteProbe N y))

theorem inner_vector (L : C(SpinConfiguration N, ℝ) →L[ℝ] ℝ) (y : Site) (u : SpinSpace N) :
    ⟪u, vector L y⟫_ℝ = L (siteProbe N y u) := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem siteRead_kernel (β : ℝ) (y : Site) (x : Spin N) (w : SpinSpace N) :
    siteRead N y (kernel β x w) = NormedSpace.exp (β • siteProbe N y (w - x.val)) := by
  ext σ
  rw [siteRead_apply, kernel_apply, PhaseDiagram.Laplace.exp_smul_apply, siteProbe_apply]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
