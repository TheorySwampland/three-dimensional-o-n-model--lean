module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Abel

/-! Elementary operations on weighted layers, scalar and shift
terms, and the projection to the invariant subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Filter Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays canon summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average average_apply average_carry
  average_input zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers Invariant)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hh : Homogeneous p} {β : Group3 →* Equiv.Perm A}
    {m k n : ℕ} {K : Channel (width m) A} {b d D E B : ℝ} {H G : Layers A}
    {X Y Z : Hilbert p}

theorem sum_layers (hk : 1 ≤ k) (h : Decays p k d D H) (g : Decays p k d E G) :
    Decays p k d (D+E) (H+G) := by
  have h₀ : Decays p k d E (-G) := by
    simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using g.scale (-1)
  simpa only [sub_neg_eq_add] using decays_sub hk h h₀

theorem summed_add (hk : 1 ≤ k) (hd : 0 < d)
    (h : Decays p (2*k) d D H) (g : Decays p (2*k) d E G) :
    summed p (H+G) = summed p H + summed p G := by
  have hu (i : Fin 2) (_ : i ∈ univ) :
      Decays p (2*k) d (if i = 0 then D else E) (if i = 0 then H else G) := by
    split
    · exact h
    exact g
  simpa [Fin.sum_univ_two] using summed_sum hu hd hk

theorem shift_scale (h : Shifts hh k d D X) (c : ℝ) : Shifts hh k d (|c| * D) (c • X) := by
  obtain ⟨a,f,hf,rfl⟩ := h
  refine ⟨c*a,fun u => c • f u,fun u => (hf u).scale c,?_⟩
  simp only [smul_add,smul_smul,smul_sum,summed_scale,map_smul,smul_sub]

theorem shift_sub (hk : 1 ≤ k) (hd : 0 < d) (h : Shifts hh (2*k) d D X)
    (g : Shifts hh (2*k) d E Y) : Shifts hh (2*k) d (D+E) (X-Y) := by
  have h₀ : Shifts hh (2*k) d E (-Y) := by
    simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using shift_scale g (-1)
  rw [sub_eq_add_neg]
  exact Shifts.add hd hk h h₀

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem invariant_sum (h : Invariant β H) (g : Invariant β G) : Invariant β (H+G) := by
  intro r a y
  simp only [Pi.add_apply,h r a y,g r a y]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem invariant_fixed (h : Invariant β H) : average β H = H := by
  funext r x
  rw [average_apply]
  simp only [fun a => h r a x,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

theorem fixed (hp : ∀ S x, 0 < entries p S x) (hk : 1 ≤ k) (hd : 0 < d)
    (hs : Symmetric β p) (hK : Respects β K) (h : Decays p (2*k) d D H) (hi : Invariant β H) :
    hs.projection hK (summed p H) = summed p H := by
  rw [hs.project_summed hK hp hk hd h,invariant_fixed hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
