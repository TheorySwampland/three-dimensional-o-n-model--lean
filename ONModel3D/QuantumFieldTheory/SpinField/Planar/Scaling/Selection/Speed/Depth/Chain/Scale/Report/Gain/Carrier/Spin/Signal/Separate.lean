module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Readings
import Mathlib.Tactic.Positivity

/-! A fixed coefficient vector gives a fixed regular letter test.
Visibility rules out the zero test, so its marginal coordinates
give a nonzero detector response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Critical NonGaussian
open Recursion (Visible testRows)
open Selection.Meet.Reading (Hilbert)
open Selection.Meet.Restart
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Setup Outer)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {h : ∀ S x, 0 < entries q S x}
    {I : Type} [Fintype I] {κ γ : ℝ}


def panel (h : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q) (j : Probe.Index A) (n : ℕ) : (I → ℝ) →L[ℝ] ℝ :=
  probeRow h hh (L n) j

variable {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q} {M : ℕ → (I → ℝ) →L[ℝ] (I → ℝ)}

theorem fixed_ne (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q)
    (hL : ColumnBounds h L) (hγ : 0 ≤ γ) {J : Finset (Probe.Index A)}
    (hv : Visible M (testRows (panel h hh L) J) γ)
    {x : (I → ℝ)} (hx : x ≠ 0) (hm : x = ∑' n, M n x) :
    (∑' n, L n x) ≠ 0 := by
  intro hz
  have he (j : Probe.Index A) : (∑' n, panel h hh L j n x) = 0 := by
    rw [show (∑' n, panel h hh L j n x) = _ from
      probe_series hκ hp hh j hL (fun _ => x) ⟨‖x‖,fun _ => le_rfl⟩,hz,probe_empty hκ hp]
  have hs (j : Probe.Index A) : Summable fun n => panel h hh L j n x :=
    Summable.of_norm_bounded ((row_summable hκ hp hh j hL).mul_right ‖x‖)
      fun n => (panel h hh L j n).le_opNorm _
  have htotal : (∑' n, testRows (panel h hh L) J n x) = 0 := by
    have hsum : Summable fun n => testRows (panel h hh L) J n x :=
      Pi.summable.mpr fun j => hs j.val
    funext j
    rw [Pi.tsum_apply hsum]
    exact he j.val
  let c := ‖x‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hn : ‖c • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg hc.le,show c = ‖x‖⁻¹ from rfl,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hh₁ := hv (fun _ => c • x) (fun n _ => hn.le.trans (Real.one_le_exp (by positivity)))
    (fun _ _ => by simp only [map_smul,tsum_const_smul'']; exact congrArg (c • ·) hm)
    (fun _ _ => by simp only [map_smul,tsum_const_smul'',htotal,smul_zero])
  exact hx ((smul_eq_zero.mp hh₁).resolve_left hc.ne')

omit [Fintype A] [MeasurableSingletonClass A] in
theorem kernel_fixed {P : Hilbert q →L[ℝ] Hilbert q} {U : (I → ℝ) →ₗ[ℝ] Hilbert q}
    {x : (I → ℝ)} (hx : x ≠ 0) (hm : x = ∑' n, M n x)
    (hs : Summable fun n => stationaryKernel P U M n x) :
    P (∑' n, stationaryKernel P U M n x) = ∑' n, stationaryKernel P U M n x := by
  have ht : Summable fun n => M n x := by
    by_contra hn
    exact hx (hm.trans (tsum_eq_zero_of_not_summable hn))
  let U' := U.toContinuousLinearMap
  have hy := ht.hasSum
  rw [← hm] at hy
  have hu := U'.hasSum hy
  have hp := P.hasSum (hs.hasSum.sub hu)
  have he : (∑' n, stationaryKernel P U M (n+1) x) =
      P ((∑' n, stationaryKernel P U M n x) - U x) := hp.tsum_eq
  conv_rhs => rw [hs.tsum_eq_zero_add]
  rw [kernel_zero,he,map_sub,add_comm,sub_add_cancel]

variable [Nonempty A] {Q : FieldLaw 2} {m r : ℕ} {Δ : ℝ} {v : Model Q Δ m A}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed

theorem separates (s : Setup v r) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hκ : 0 < κ) (hq : Lower v.q κ)
    {U : (I → ℝ) →ₗ[ℝ] Hilbert v.q} (hu : ∀ x, U x ∈ symmetricSubspace v)
    (hL : ColumnBounds (model_positive v) (stationaryKernel P U M))
    (hγ : 0 ≤ γ) {J : Finset (Probe.Index A)}
    (hv : Visible M (testRows (panel (model_positive v) v.homogeneous (stationaryKernel P U M)) J) γ)
    (x : (I → ℝ)) (hx : x ≠ 0) (hm : x = ∑' n, M n x) :
    ∃ z : Fin r → ℝ, z ≠ 0 ∧ (∑' n, stationaryKernel P U M n x) = (s.potential z).val := by
  have hs := hL.series (fun _ => x) ⟨‖x‖,fun _ => le_rfl⟩
  obtain ⟨y,hy,hy'⟩ := series_symmetric v hs (fun n => kernel_symmetric v hu M n x)
  change y.val = _ at hy'
  have hf : Layer.advance v.homogeneous v.estimates y = y := by
    apply Subtype.ext
    rw [← stationary_step v.homogeneous (model_positive v),hy']
    exact kernel_fixed hx hm hs.summable
  have hne : y ≠ 0 := by
    intro h
    exact fixed_ne hκ hq v.homogeneous hL hγ hv hx hm (hy'.symm.trans (congrArg Subtype.val h))
  obtain ⟨z,hz,hz'⟩ := fixed_potential s hν hS hp hQ he y hy hf hne
  exact ⟨z,hz,hy'.symm.trans (congrArg Subtype.val hz')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
