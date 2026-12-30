module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Axes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
import Mathlib.Tactic.Linarith

/-! Both translations of the interval model have short-time localization on
concentric disks. Together they generate the modular group of the unit disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Complex Filter
open scoped Topology InnerProductSpace Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Translation Flow mem_conjugate)
open UniqueCFT.Geometry.Pulse (position time)
open UniqueCFT.Modular.Inclusion (Ground mirror modularFlow)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.Pressure (heat)
open Equator.Rigid.Special.Axis.Dilation (Space Speed unit position_shift time_shift core)
open Real (log)

variable {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

private theorem clock_short (s : Space G T R) (r b : ℝ) (_hr : 0 < r) (hb : r < b) :
    ∃ δ > (0:ℝ), ∀ t, |t| < δ → ∀ X ∈ disk G r, (clock T t).conjStarAlgEquiv X ∈ disk G b := by
  refine ⟨b-r,sub_pos.mpr hb,fun t ht X hx => ?_⟩
  have hn : conjugate (clock T t) (disk G r) ≤ disk G b := by
    change conjugate (translation T (t • unit)) (G.net.alg (core r)) ≤ G.net.alg (core b)
    rw [translate_eq s.covariant]
    refine G.net.mono ?_
    rintro _ ⟨v,hv,rfl⟩
    change ‖position v‖ + |time v| < r at hv
    change ‖position (v + t • unit)‖ + |time (v + t • unit)| < b
    rw [position_shift,time_shift]
    linarith only [hv,ht,abs_add_le (time v) t]
  refine hn ?_
  rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
  exact hx

private theorem reflected_short (s : Space G T R) {J : Conjugation E}
    (ho : ∀ r, 0 < r → ∀ X ∈ disk G r, J.push X ∈ (disk G r⁻¹).commutant)
    (hi : ∀ r, 0 < r → ∀ X ∈ (disk G r).commutant, J.push X ∈ disk G r⁻¹)
    (r b : ℝ) (hr : 0 < r) (hb : r < b) :
    ∃ δ > (0:ℝ), ∀ t, |t| < δ → ∀ X ∈ disk G r,
      (turn J (clock T (-t))).conjStarAlgEquiv X ∈ disk G b := by
  have hv := inv_pos.mpr (hr.trans hb)
  have hu : b⁻¹ < r⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt hr hb
  obtain ⟨δ,hδ,hd⟩ := clock_short s b⁻¹ r⁻¹ hv hu
  refine ⟨δ,hδ,fun t ht X hx => ?_⟩
  have hh : (clock T (-t)).conjStarAlgEquiv (J.push X) ∈ (disk G b⁻¹).commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hy => ?_
    have he := VonNeumannAlgebra.mem_commutant_iff.mp (ho r hr X hx) _ (hd t ht Y hy)
    have hz := congrArg (clock T (-t)).conjStarAlgEquiv he
    rwa [map_mul,map_mul,flow_back] at hz
  have hz := hi _ hv _ hh
  rw [inv_inv] at hz
  have he (g : Motion E) : (turn J g).conjStarAlgEquiv X = J.push (g.conjStarAlgEquiv (J.push X)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hs : (turn J g).symm x = J.act (g.symm (J.act x)) := by
      rw [LinearIsometryEquiv.symm_apply_eq,turn_apply,J.twice,g.apply_symm_apply,J.twice]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hs,turn_apply,J.push_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,J.push_apply]
  rwa [he]

theorem disk_axes (h : Speed G T) (s : Space G T R)
    {N : Set ℂ → VonNeumannAlgebra E} {D : VonNeumannAlgebra E} {P : Set E} {C : Conjugation E}
    (S : Stage N D P G.vacuum (inversion h) C (scaling h) (heat s.clock))
    (he : ∀ r, N (disc r) = disk G r) :
    Axes (disk G) G.vacuum (scaling h) (heat s.clock) (fun a => (inversion h).push (heat s.clock a)) := by
  have ho (r) (hr : 0 < r) (X) (hx : X ∈ disk G r) : (inversion h).push X ∈ (disk G r⁻¹).commutant := by
    rw [← he] at hx ⊢
    exact S.flip_out hr hx
  have hi (r) (hr : 0 < r) (X) (hx : X ∈ (disk G r).commutant) : (inversion h).push X ∈ disk G r⁻¹ := by
    rw [← he] at hx ⊢
    exact S.flip_in hr hx
  let u := clock T
  let l := scaling h
  let J := inversion h
  have hf (t) : u t G.vacuum = G.vacuum := s.fixed _
  have hu (t : ℝ) (x : E) : s.clock.act t x = u t x := DFunLike.congr_fun (s.clock_continues t) x
  have hc := cones h s
  have hm := middle_disk h s
  let d := disk_standard h one_pos
  have hg : (u (-1) * l (log 2)) G.vacuum = G.vacuum := (congrArg (u (-1)) (S.fixed _)).trans (hf _)
  have hw := mirror_transport hc.middle d hg hm
  obtain ⟨q,b,ht,hr,A,hA⟩ := hc.triangle
  have hj (g : Motion E) : turn J g = u (-1) * l (log 2) *
      turn (mirror hc.middle) ((u (-1) * l (log 2))⁻¹ * g * (u (-1) * l (log 2))) *
        (u (-1) * l (log 2))⁻¹ := by
    change ∀ x, J.act ((u (-1) * l (log 2)) x) =
      (u (-1) * l (log 2)) ((mirror hc.middle).act x) at hw
    generalize u (-1) * l (log 2) = c at hw
    refine LinearIsometryEquiv.ext fun x => ?_
    obtain ⟨y,rfl⟩ := c.surjective x
    change J.act (g (J.act (c y))) =
      c ((mirror hc.middle).act (c.symm (g (c ((mirror hc.middle).act (c.symm (c y)))))))
    rw [c.symm_apply_apply,← hw,← hw,c.apply_symm_apply]
  have hk (v : ℝ) : turn J (u v) = q v := (hj _).trans (ht.symmetric_translation hr v)
  have ha (t : ℝ) (x : E) : A.act t x = turn J (u (-t)) x := by rw [hk,hA]
  refine ⟨d,S.fixed,?_,u,fun t => turn J (u (-t)),
    ⟨hf,⟨s.clock,hu,fun _ _ _ => rfl⟩,clock_short s⟩,
    ⟨?_,⟨A,ha,fun _ hb => push_heat ha hu hb.le⟩,reflected_short s ho hi⟩,?_⟩
  · intro t r _ X hx
    rw [← disk_dilate h s,mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hx
  · intro t
    change J.act (u (-t) (J.act G.vacuum)) = _
    rw [show J.act G.vacuum = G.vacuum from S.fixed_flip,hf]
    exact S.fixed_flip
  · intro U h₁ h₂
    have hq (v : ℝ) : q v ∈ U := by simpa only [neg_neg,hk] using h₂ (-v)
    have hl := generate ht U h₁ hq
    refine ⟨hl,fun t => ?_⟩
    rw [unitary_covariant hc.middle.1 hc.middle.2 hm hg d.1 d.2]
    change u (-1) * l (log 2) * (modularFlow (standard hc.middle.1 hc.middle.2) t) *
      (u (-1) * l (log 2))⁻¹ ∈ U
    rw [ht.left,mul_inv_rev,← l.neg,← u.neg]
    exact mul_mem (mul_mem (mul_mem (h₁ _) (hl _)) (mul_mem (hq _) (hl _))) (mul_mem (hl _) (h₁ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
