module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Total

/-! At the physical point use estimates at all orders for the same
columns. This places their differences in the summable class used by
the lattice observation theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable [Nonempty A] {f : Frame x F}

open Carrier.Spin.Signal (SeriesBounds)

def Permanent (f : Frame x F) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ a : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ e ≥ (0:ℝ),
    f.Estimate k a c C d e

theorem permanent (h : ∀ k : ℕ, 2 ≤ k → ∃ a N : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∃ d > (0:ℝ), ∃ e ≥ (0:ℝ), Nonempty (f.Data k a N c C d e)) : f.Permanent := by
  intro k hk
  obtain ⟨a,N,c,hc,C,hC,d,hd,e,he,⟨t⟩⟩ := h k hk
  obtain ⟨H,hH,hE⟩ := envelope a hc
  obtain ⟨P,_,L,hL⟩ := Spectrum.cut m (a+a) hd (polynomial_pos N a hC) (half_pos hc)
  let R := max C (max (polynomial N a C) (P*reserve C H*defectCost C e))
  have h₀ : C ≤ R := le_max_left _ _
  exact ⟨a+a,c,hc,R,hC.trans_le h₀,d/2,half_pos hd,e,he,t.estimate hk hd hc hC.le hH.le hE
    hL h₀ (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))⟩

theorem Permanent.series (h : f.Permanent) (z : F) :
    SeriesBounds x.strict (Spectrum.delta (f.column z)) := by
  intro k hk
  have hk' : 2 ≤ 2*k := by omega
  obtain ⟨a,c,hc,C,hC,d,hd,e,he,g⟩ := h (2*k) hk'
  obtain ⟨α,hα,ha,_,hs⟩ := Spectrum.separates (half_pos hd) hc (add_nonneg he (half_pos hd).le)
  let B := amplitude d C e*‖z‖
  have ht : Summable (fun n : ℕ => exp (-(α*n))) := by
    simpa only [pow_zero,one_mul,neg_mul] using Real.summable_pow_mul_exp_neg_nat_mul 0 hα
  refine ⟨α/2,half_pos hα,_,((ht.mul_left B).mul_right (exp α)).mul_right
    ((1-exp (-(α/2)))⁻¹),fun i => ?_⟩
  exact (g.crude.slim g.inverse g.defect hk' hC.le ha hs z i).decays (by omega) hα

theorem Permanent.smooth (h : f.Permanent) (z : F) (hv : Tendsto (f.column z) atTop (𝓝 V)) :
    ∃ c > (0:ℝ), ∃ D, Decays p 2 c D (canon x.strict V) := by
  obtain ⟨a,c,hc,C,hC,d,hd,e,he,g⟩ := h 2 le_rfl
  obtain ⟨α,hα,ha,hb,hs⟩ := Spectrum.separates (half_pos hd) hc (add_nonneg he (half_pos hd).le)
  obtain ⟨u⟩ := lift g.crude g.inverse g.defect le_rfl hC.le hα ha hb hs
  rw [tendsto_nhds_unique hv (u.converges z)]
  exact ⟨_,half_pos hα,_,(u.smooth z).decays (by decide) hα⟩

theorem Permanent.sum (h : f.Permanent) (z : F) (hv : Tendsto (f.column z) atTop (𝓝 V)) :
    (∑' n, Spectrum.delta (f.column z) n) = V - f.seed z :=
  tendsto_nhds_unique (h.series z).summable.hasSum.tendsto_sum_nat
    ((hv.sub_const _).congr fun i => by rw [Spectrum.sum_deltas,f.column_zero])

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
