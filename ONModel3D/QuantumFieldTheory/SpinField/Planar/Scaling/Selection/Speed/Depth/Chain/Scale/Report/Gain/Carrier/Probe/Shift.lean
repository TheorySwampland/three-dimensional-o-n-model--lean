module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! The root difference is the absolutely convergent sum over all
translates of the potential. Reindexing that sum kills unit translation
differences, so they cannot change any probe. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Filter Finset MeasureTheory Reference
open Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ d D : ℝ} {f g : ∀ r, Word A r → ℝ}

theorem root_gradient (hh : Homogeneous p) (hd : 0 < d) (hf : Decays p 2 d D f) :
    Layer.difference p 0 (root hh f) = Carrier.gradient hh f 0 :=
  touch_gradient hh hd le_rfl hf (m := 0) (Critical.mem_box_norm.mpr (by simp))

private def inspect (hh : Homogeneous p) (u : Site) : Hilbert p →L[ℝ] Hilbert p :=
  (Layer.difference p 0).comp (translate hh u)

private theorem root_series (hh : Homogeneous p) (hd : 0 < d) (hf : Decays p 2 d D f) :
    HasSum (fun u => inspect hh u (summed p f)) (Layer.difference p 0 (root hh f)) := by
  let F (x : ℕ × Site) := Layer.difference p 0 (atom hh f x.1 x.2)
  have h₀ : (0 : Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  have hz (r : ℕ) {u : Site} (hu : u ∉ box (0+r)) : F (r,u) = 0 := atom_difference hh f h₀ hu
  have hs : Summable fun x => ‖F x‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun r => ?_,?_⟩
    · exact summable_of_ne_finset_zero (s := box (0+r)) fun u hu => by rw [hz r hu,norm_zero]
    have hw := sum_card_weight hd (u := layer_size p 2 f) (fun _ => lpNorm_nonneg) hf.summable 0
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun r => ?_)
      (hw.mul_left 2)
    rw [tsum_eq_sum (s := box (0+r)) fun u hu => by rw [hz r hu,norm_zero]]
    refine (sum_le_sum (g := fun _ => 2*layer_size p 2 f r) fun u _ => ?_).trans_eq ?_
    · refine (Layer.difference_bound 0 _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine (Meet.Reading.Orbit.Moment.two_le le_rfl (atom_memLp hh f r u 2)).trans_eq ?_
      exact Layer.translate_norm hh u _ 2
    · rw [sum_const,nsmul_eq_mul]
      ring
  have he : ∑' x, F x = Carrier.gradient hh f 0 := hs.of_norm.tsum_prod
  have ht : HasSum (F ∘ Prod.swap) (Carrier.gradient hh f 0) :=
    (Equiv.prodComm Site ℕ).hasSum_iff.mpr (hs.of_norm.hasSum_iff.mpr he)
  rw [root_gradient hh hd hf]
  exact ht.prod_fiberwise fun u => (inspect hh u).hasSum
    (Transport.summed_hasSum hd (k := 1) le_rfl hf)

private theorem shift_sum (hh : Homogeneous p) (hd : 0 < d) {V : Hilbert p}
    (hs : Couple.Shifts hh 2 d D V) : HasSum (fun u => inspect hh u V) 0 := by
  obtain ⟨c,b,hb,rfl⟩ := hs
  have hc : HasSum (fun u => inspect hh u (c • (Hilbert.tests p).one)) 0 := by
    have he : Layer.difference p 0 (Hilbert.tests p).one = 0 :=
      sub_eq_zero.mpr (LocalTest.condition_one 0).symm
    simp only [map_smul,inspect,ContinuousLinearMap.comp_apply,Layer.translate_one,he,smul_zero]
    exact hasSum_zero
  have hu (v : ↥(box 1)) : HasSum (fun u => inspect hh u
      (translate hh v.val (summed p (b v)) - summed p (b v))) 0 := by
    have h := root_series hh hd (hb v)
    have h' := (Equiv.addRight v.val).hasSum_iff.mpr h
    simpa only [map_sub,inspect,ContinuousLinearMap.comp_apply,Function.comp_def,
      Equiv.coe_addRight,translate_apply_add,sub_self] using h'.sub h
  simpa only [map_add,map_sum,sum_const_zero,zero_add] using
    hc.add (hasSum_sum (s := univ) fun v _ => hu v)

theorem shifts (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p) (j : Index A)
    (hd : 0 < d) (hf : Decays p 2 d D f) (hg : Decays p 2 d D g)
    (hs : Couple.Shifts hh 2 d D (summed p f - summed p g)) : read hh j f = read hh j g := by
  have ht := shift_sum hh hd hs
  simp only [map_sub] at ht
  have hz := ((root_series hh hd hf).sub (root_series hh hd hg)).unique ht
  rw [← map_sub] at hz
  have hx (a : A) : replace a (root hh f) - replace a (root hh g) = root hh f - root hh g := by
    rw [← replace_sub hκ hp]
    exact replace_eq hκ hp a (sub_eq_zero.mp hz).symm rfl
  have he : replace j.2.1 (root hh f) - replace j.2.2 (root hh f) =
      replace j.2.1 (root hh g) - replace j.2.2 (root hh g) := by
    rw [← sub_eq_zero,sub_sub_sub_comm,hx,hx,sub_self]
  rw [read,read,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
