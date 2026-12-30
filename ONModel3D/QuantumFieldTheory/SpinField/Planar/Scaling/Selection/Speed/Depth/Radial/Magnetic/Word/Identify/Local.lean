module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh

/-! A locally small correction preserves identification. Enforce its
bound at consecutive visits before testing arbitrary subsequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Topology
open Asymptotics

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {κ : Type*} {F : Flow.Frame κ} {β s₀ ℓ : ℝ}
    {z t : ℕ → Table.Map F.Tone} {o : Table.Map F.Tone}
    {X : Type*} [NormedAddCommGroup X] {d : ℕ → X}
    {hν : IsFreeBoundaryState betaChi ν}

private theorem transfer {l : Filter ℕ} {r : ℕ → X}
    (hr : Tendsto r l (𝓝 0)) (h : (fun n => z n - t n) =O[l] r)
    (hz : Tendsto z l (𝓝 o)) : Tendsto t l (𝓝 o) := by
  simpa only [sub_sub_cancel,sub_zero] using! hz.sub (h.trans_tendsto hr)

/-- The correction only needs a bound by the detector near the target law.
A null extension of this detector supplies a test on arbitrary indices. -/
theorem Reads.identifies_of_local (h : Reads hν F β (mesh s₀ ℓ) t)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ)
    (hlocal : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[visit ν S p Q s₀ ℓ] d)
    (hc : (fun n => z n - t n) =O[visit ν S p Q s₀ ℓ] d)
    (hz : Tendsto z (visit ν S p Q s₀ ℓ) (𝓝 o)) :
    Chain.Scale.Cap.Identifies ν S p Q s₀ ℓ z o := by
  let l := visit ν S p Q s₀ ℓ
  obtain ⟨r,hr,hd⟩ := hlocal
  have hb : (fun n => z n - t n) =O[l] r := hc.congr' EventuallyEq.rfl hd.symm
  have hΔ := (hw.primary hν hS hp hQ).2.1
  have hmove : Tendsto (fun n => n + 1) l l := by
    simpa only [show move 1 = (fun n : ℕ => n + 1) from funext move_one] using
      fixed_move hν hS hp hQ hΔ hℓ s₀ 1
  obtain ⟨P,hP,hid⟩ := h.identifies hS hp hw hℓ (fixed_recurrent hν hS hp hQ hΔ hℓ s₀)
    (transfer (hr.mono_left inf_le_left) hb hz)
  obtain ⟨C,hC⟩ := hb.bound
  let W := fun n => ‖z n - t n‖ ≤ C * ‖r n‖
  have hW : ∀ᶠ n in l, W n := hC
  refine ⟨fun n => P n ∧ W n,?_,?_⟩
  · filter_upwards [hP,hW,hmove.eventually hW] with n hn hu hv
    exact ⟨⟨hn.1,hu⟩,hn.2,hv⟩
  intro a ha hpa hza
  exact hid a ha (hpa.mono fun _ hn => hn.1)
    (transfer (hr.comp ha) (IsBigO.of_bound C (hpa.mono fun _ hn => hn.2)) hza)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
