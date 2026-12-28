module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Room

/-! For the stationary mesh the local and bounded entries are
available on every shell. Only the tensor price on the indicated
time interval enters the uniform constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Filter Cover Stress.Fixed.Construction
open Equator.Peak.Wall (terminal tendsto_terminal)
open Stress.Fixed.Construction.Mesh (Parameters depth_one reportScale_le_one)
open Speed (spacing error)
open Contact (width)

variable {ν : Law} {U : ℝ → Raw} {α β ξ σ A : ℝ} {k : ℕ}

def TensorWindow (U : ℝ → Raw) (ξ : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, ∀ᶠ t in atTop, ∀ s : ℝ,
    |s - t| ≤ C * t^ξ → Ward.price₃ (U t) s ≤ B

theorem TensorWindow.bound (hU : TensorWindow U ξ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop,
      ∀ d, ∀ z ∈ offsets (spacing t) (width ξ (2*σ) t)
        (horizon (spacing t) (error ξ t ^ σ)) d, Ward.price₃ (U t) (instant t d) ≤ B := by
  obtain ⟨C,hC,hp⟩ := eventually_period hξ hξ₁ hσ (1 + |Real.log (1/1000)|)
  obtain ⟨B,hb⟩ := hU C hC
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hp,hb] with t hp hb d z hz
  have hm := mem_offsets.mp hz
  have hk : pack (d,.inl 0) ∈ levels (spacing t) (width ξ (2*σ) t)
      (horizon (spacing t) (error ξ t ^ σ)) :=
    Finset.mem_image.mpr ⟨(d,.inl 0),Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z,hm.1,hm.2⟩,Finset.mem_univ _⟩,rfl⟩
  have h := (shell_shift hk).trans (hp _ hk)
  rw [unpack_pack] at h
  exact (hb _ h).trans (le_max_right ..)


theorem network (hν : IsFreeBoundaryState betaChi ν)
    (W : Stress.Fixed.Construction.Mesh.Grid.Window) (H : Stress.Fixed.Construction.Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α β) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * β)
    (ht : TensorWindow (fun t => Change.reading (Stress.Fixed.Construction.Mesh.Grid.Net.reading W ν H k)
      (reportScale α β) A (terminal t)) ξ) :
    Network ν (fun t => Change.reading (Stress.Fixed.Construction.Mesh.Grid.Net.reading W ν H k)
      (reportScale α β) A (terminal t)) ξ σ := by
  obtain ⟨B,hB,hb⟩ := ht.bound hξ hξ₁ hσ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,network_room hp hA hξ hξ₁ hσ hδ,
    tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4)] with t hb hr hℓ
  have hM := depth_one hA (reportScale_pos α β (terminal t)) (reportScale_le_one ..)
  have hU := Change.sample_local hν W H hk hℓ hM (le_refl 102)
  have hV := (Change.sample_translates hν W H hk hℓ hM (le_refl 102)).smooth_local
    hU (Change.radius (reportScale α β) (terminal t))
  intro d z hz
  refine ⟨_,_,hV,?_,hr d z hz,hb d z hz⟩
  exact (Change.reading_data hν W H hk hℓ hM).bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
