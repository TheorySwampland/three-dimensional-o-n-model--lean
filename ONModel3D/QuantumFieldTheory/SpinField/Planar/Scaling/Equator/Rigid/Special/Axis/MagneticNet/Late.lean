module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Measured

/-! Frames on all magnetic cluster laws produce the moving-radius source
along every late sequence. Quiet windows then exist, and one of their
supporting laws is conformal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian StatisticalMechanics
open Loop.Time
open Light.Plane (nested nested_le Hilbert)
open Selection.Speed (spacing)
open Real Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {α b M : ℝ} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hf : ∀ Q ∈ clusterLaws ν S p, Framed hν hS p Q)

include hν hS hp hf

/-- Every late sequence has a subsequence with one physical source at its magnetic limit. -/
theorem sampled (ht : Tendsto t atTop atTop) : Lower.Sampled.{0} t := by
  obtain ⟨k,Q,hk,hl⟩ := (Equator.probe_trajectory hν hS hp).compact t ht
  have hk' := ht.comp hk.tendsto_atTop
  have ha : Vanishing (spacing ∘ t ∘ k) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hk'
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,ha,hl⟩
  have hn := (cluster_competes hν hS hp hQ).1
  obtain ⟨ρ,_,Y,X,r,U,hu,W,hW,D,hm,hfr⟩ := hf Q hQ (t ∘ k) hk' hl hn
  have he (n : ℕ) : ((spacing ∘ t ∘ k) n).val = (Real.exp ((t ∘ k) n))⁻¹ := Real.exp_neg _
  obtain ⟨K⟩ := physical_kinematics r hν hS ha hl hn hu hW hk' he hp hm hfr
  exact ⟨k,U,nested U W,Hilbert hν (nested_le U hW) (hk'.mono_left hu),inferInstance,inferInstance,
    inferInstance,Recovery.Plane.Physical.separable hν hS ha hl hn hu hW hk' he,_,hu,
    hk'.mono_left hu,nested_le U hW,inferInstance,
    ⟨Disk.source hν hS ha hl hn hu hW hk' he K⟩⟩

theorem late (ha : α ∈ Ioo (0:ℝ) (1/64)) : Lower.Late (Plane.entropy ν) α b M :=
  Lower.late_of_source hν ha fun _ ht _ => sampled hν hS hp hf ht

/-- The angular tables used for quiet windows exist once all cluster laws carry frames. -/
theorem ready : ∃ (α b c : ℝ) (T : ℕ → ℝ) (C γ : ℝ), Ready (Plane.entropy ν) α b c T C γ := by
  have ha : (1/128:ℝ) ∈ Ioo (0:ℝ) (1/64) := by constructor <;> norm_num
  obtain ⟨b,M,hb,_,h⟩ := prepare_of_motion hν ha
  obtain ⟨T,C,γ,hr⟩ := h b ⟨hb.1,le_rfl⟩ (late hν hS hp hf ha) (log (1/32))
    (by rw [exp_log (by norm_num)])
  exact ⟨_,_,_,T,C,γ,hr⟩

/-- Frames on every cluster law suffice for one inversion patch of the critical field. -/
theorem patch_of_frames : ConformalFieldTheory.HasPatch ν S := by
  obtain ⟨_,_,_,_,_,_,hr⟩ := ready hν hS hp hf
  exact has_patch hν hS hp hr hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
