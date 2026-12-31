module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Configure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Power.Annular
import Mathlib.Tactic.NormNum

/-! Both lists can be chosen at the auxiliary height. The setting
chooses a common leg unit before the tuning and upper budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Filter
open Network.Flow.Coordinate (synth read dual component chart single)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Outside state state_tab tab clean_tab)
open Mobius.Table.Power.Annular (kit)
open Eliminate (low realize realize_apply)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace


variable {Q : FieldLaw 2} {Δ P : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ P)] (e : OrthonormalBasis κ ℝ (low Q Δ P))
    {a b : ℝ} (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (hb : b ≤ Mobius.Table.unit/2)

include hb

theorem linearKit (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ) :
    LinearKit (normalizedKernel Q) Δ (kit e c d)
      (synth e (realize e c Q Δ)) (read e (adjoint (realize e d Q Δ)))
      (dual e (realize e c Q Δ) (adjoint (realize e d Q Δ))) := by
  classical
  have hu : b ≤ 1 := hb.trans (by unfold Mobius.Table.unit; norm_num)
  refine ⟨fun i => clean_tab hu (c i),fun i => clean_tab (by norm_num) (d i),?_,?_,?_⟩
  · intro a
    change realize e c Q Δ ((chart e).symm a) = ∑ i, a i • state (normalizedKernel Q) Δ (tab (c i))
    rw [realize_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Coordinate.component,ContinuousLinearEquiv.apply_symm_apply,state_tab hK hu]
  · intro x j
    have hb : realize e d Q Δ (e j) = state (normalizedKernel Q) Δ (tab (d j)) := by
      rw [realize_apply,state_tab hK (by norm_num)]
      simp only [orthonormal_iff_ite.mp e.orthonormal,ite_smul,one_smul,zero_smul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change chart e (adjoint (realize e d Q Δ) x) j = ⟪state (normalizedKernel Q) Δ (tab (d j)),x⟫_ℝ
    rw [Coordinate.component,ContinuousLinearMap.adjoint_inner_right,hb]
  · intro i j
    rw [entry_apply]
    let D := ((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ
    change ⟪e i,D (e j)⟫_ℝ = chart e (D ((chart e).symm (Pi.single j 1))) i
    rw [Coordinate.single,Coordinate.component]

theorem small (i : κ) :
    (kit e c d).inner i ∈ Mobius.Table.Clean (Mobius.Ball 0 Mobius.Table.unit) :=
  Mobius.Table.clean_mono (Mobius.Table.inner_ball 0 Mobius.Table.unit)
    (clean_tab (r := Mobius.Table.unit) (hb.trans (by unfold Mobius.Table.unit; norm_num)) (c i))

variable (s : Spectrum Q Δ) {A β C : ℝ} {j : ℕ}

include s in
theorem realize_frames (hA : 4096 ≤ A) (hB : A^2 < β^j)
    (hg : 4 * Real.exp 1 ≤ β^j) (hβ : 1 < β) (hj : j ≠ 0) (hC : 0 < C) :
    let z := configure Δ A c d hβ hj hC
    ∀ᶠ l : ℕ in atTop, ∀ N : Tuning κ, (z.frame l 0 le_rfl).Soft N →
      ∀ᶠ K : ℝ in atTop, ∃ hK : 0 ≤ K,
        Realization (z.frame l K hK) N (normalizedKernel Q) Δ (kit e c d)
          (synth e (realize e c Q Δ)) (read e (adjoint (realize e d Q Δ)))
          (dual e (realize e c Q Δ) (adjoint (realize e d Q Δ))) := by
  intro z
  filter_upwards [z.fit_annular hb hA hB hg] with l hf N hs
  filter_upwards [eventually_ge_atTop (0:ℝ),z.paid (hf 0 le_rfl) hs] with K hK hp
  exact ⟨hK,s.system.geometry,linearKit e c d hb s.system.geometry.conformal,
    small e c d hb,hf K hK,hs,hp hK,z.prints l hK _ (fun _ => rfl) (fun _ => rfl)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
