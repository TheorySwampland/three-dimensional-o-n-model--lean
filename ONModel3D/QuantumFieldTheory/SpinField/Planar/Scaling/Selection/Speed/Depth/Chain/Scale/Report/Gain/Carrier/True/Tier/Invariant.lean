module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Cube and color averaging preserves the defining one-site derivative
of a potential. The gradient is computed after summing all translated
layers touching a fixed box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Restart
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    (h : Symmetric β p) (hK : Respects β K)

theorem Symmetric.whole_fixed (a : Group3) (n : ℕ) :
    (h.action hK).operator a⁻¹ (whole p n) = whole p n := by
  rw [whole,Layer.Cubic.operator_expand]
  refine congrArg ((Hilbert.tests p).expand (box n)) (funext fun x => ?_)
  simp only [Function.comp_apply,h.pattern hK,h.mass]

theorem Symmetric.rotate_touch (hh : Homogeneous p) (a : Group3) (f : ∀ r, Word A r → ℝ) (n r : ℕ) :
    (h.action hK).operator a⁻¹ (touch hh f n r) = touch hh (rotate β a f) n r := by
  let U := h.action hK
  rw [touch,touch,packet,packet,map_sum]
  refine sum_equiv (U.site a⁻¹) (U.cube a⁻¹ _) fun i _ => ?_
  rw [atom,atom,Layer.Cubic.operator_shift,h.expand hK]

variable {k : ℕ} {d D : ℝ} {f : ∀ r, Word A r → ℝ}

include h hK in
theorem Symmetric.rotate_potential (hp : ∀ V x, 0 < entries p V x) (hh : Homogeneous p)
    (hd : 0 < d) (hk : 2 ≤ k) (hf : Decays p k d D f) (hu : Potential hh f) (a : Group3) :
    Potential hh (rotate β a f) := by
  let U := h.action hK
  have hr := h.rotate_decays hp a (by omega) hf
  intro i
  obtain ⟨j,rfl⟩ := (U.site a⁻¹).surjective i
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box {j}).exists
  have hj := hN (mem_singleton_self j)
  have hi := (U.cube a⁻¹ N j).mp hj
  have he : gradient hh (rotate β a f) (U.site a⁻¹ j) = U.operator a⁻¹ (gradient hh f j) := by
    rw [← touch_gradient hh hd hk hr hi,← touch_gradient hh hd hk hf hj,← operator_difference,
      ContinuousLinearMap.map_tsum _ (touch_summable hh hd hk hf N)]
    exact congrArg (Layer.difference p (U.site a⁻¹ j)) (tsum_congr fun r => (h.rotate_touch hK hh a f N r).symm)
  rw [he]
  refine (((U.operator a⁻¹).continuous.tendsto _).comp (hu j)).congr fun n => ?_
  change U.operator a⁻¹ (Layer.difference p j (whole p n)) = _
  rw [← operator_difference]
  exact congrArg (Layer.difference p (U.site a⁻¹ j)) (h.whole_fixed hK a n)

private theorem touch_average (β : Group3 →* Equiv.Perm A) (hh : Homogeneous p)
    (f : ∀ r, Word A r → ℝ) (n r : ℕ) :
    touch hh (average β f) n r =
      (Fintype.card Group3:ℝ)⁻¹ • ∑ a : Group3, touch hh (rotate β a f) n r := by
  simp only [touch,packet,atom,average,Pi.smul_apply,Finset.sum_apply,← Meet.Correction.expand_apply,
    map_smul,map_sum,← smul_sum]
  rw [sum_comm]

include h hK in
theorem Symmetric.average_potential (hp : ∀ V x, 0 < entries p V x) (hh : Homogeneous p)
    (hd : 0 < d) (hk : 2 ≤ k) (hf : Decays p k d D f) (hu : Potential hh f) :
    Potential hh (average β f) := by
  intro i
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box {i}).exists
  have hi := hN (mem_singleton_self i)
  have hr (a : Group3) := h.rotate_decays hp a (by omega) hf
  have hs (a : Group3) := (touch_summable hh hd hk (hr a) N).hasSum
  have ht := (hasSum_sum (s := univ) fun a _ => hs a).const_smul (Fintype.card Group3:ℝ)⁻¹
  have he (a : Group3) : Layer.difference p i (∑' r, touch hh (rotate β a f) N r) = gradient hh f i := by
    rw [touch_gradient hh hd hk (hr a) hi]
    exact tendsto_nhds_unique (h.rotate_potential hK hp hh hd hk hf hu a i) (hu i)
  have hc : (Fintype.card Group3:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← touch_gradient hh hd hk (h.average_decays hp (by omega) hf) hi]
  simp_rw [touch_average]
  rw [ht.tsum_eq,map_smul,map_sum]
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hc]
  exact hu i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
