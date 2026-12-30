module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
import Mathlib.Topology.Sequences

/-! Independent cutoff schedules for the two lists of pulses give the
whole product-filter Gram limit, hence strong convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Vacuum (moment)
open QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter level_pos level_top)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

section Product

variable {hm : RepresentsMoments Q M} {T : Probe.Traces hm} (h : Wick T C Ω B)

def Wick.product (n : ℕ) (w : List Letter) : H →L[ℂ] H :=
  (w.map fun b => h.pulse b (level_pos n)).prod

theorem Wick.product_nil (n : ℕ) : h.product n [] = 1 := rfl

theorem Wick.product_cons (n : ℕ) (b : Letter) (w : List Letter) :
    h.product n (b :: w) = h.pulse b (level_pos n) * h.product n w := rfl

theorem Wick.product_append (n : ℕ) (u v : List Letter) :
    h.product n (u ++ v) = h.product n u * h.product n v := by
  rw [Wick.product,List.map_append,List.prod_append]
  rfl

theorem Wick.product_star (n : ℕ) (w : List Letter) :
    star (h.product n w) = h.product n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have he : star (h.product n (b :: w)) =
        star (h.product n w) * star (h.pulse b (level_pos n)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [he,(h.pulse_self _ _).star_eq,ih,List.reverse_cons,Wick.product_append]
    rfl

end Product

variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hlow : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)

include hS hg hη hlow hR hQ hline h hd

private theorem product_pair_schedules (u v : List Letter) {j k : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => ⟪h.product (j n) u Ω,h.product (k n) v Ω⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Letter.entry))) := by
  let b := Fin.append u.reverse.get v.get
  let c (n : ℕ) : Fin (u.reverse.length + v.length) → ℝ :=
    Fin.append (fun _ => (j n : ℝ)+1) (fun _ => (k n : ℝ)+1)
  have hc (n i) : 0 < c n i := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right] <;> exact level_pos _
  have htop (i) : Tendsto (fun n => c n i) atTop atTop := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right]
    · exact level_top.comp hj
    · exact level_top.comp hk
  have hlim := Wick.word_limit hS hg hη hlow hR hQ hline hM h hd b hc htop
  have hb : (List.ofFn fun i => (b i).entry) = (u.reverse ++ v).map Letter.entry := by
    change List.ofFn (Letter.entry ∘ b) = _
    rw [← List.map_ofFn]
    unfold b
    rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  rw [hb] at hlim
  refine hlim.congr fun n => ?_
  have hlst : (List.ofFn fun i => h.pulse (b i) (hc n i)) =
      (List.ofFn fun i => h.pulse (u.reverse.get i) (level_pos (j n))) ++
      (List.ofFn fun i => h.pulse (v.get i) (level_pos (k n))) := by
    rw [← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    induction i using Fin.addCases <;> simp only [b,c,Fin.append_left,Fin.append_right]
  have hlist (w : List Letter) (m : ℕ) :
      (List.ofFn fun i => h.pulse (w.get i) (level_pos m)) =
        w.map (fun b => h.pulse b (level_pos m)) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map fun b => h.pulse b (level_pos m)) (List.ofFn_get w)
  rw [hlst,hlist,hlist,List.prod_append]
  change ⟪Ω,(h.product (j n) u.reverse * h.product (k n) v) Ω⟫_ℂ = _
  rw [← h.product_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- The product-filter limit retains the Gram entry when both cutoffs are sent to infinity independently. -/
theorem product_pair_limit (u v : List Letter) :
    Tendsto (fun nm : ℕ × ℕ => ⟪h.product nm.1 u Ω,h.product nm.2 v Ω⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Letter.entry))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro j hj
  exact product_pair_schedules hS hg hη hlow hR hQ hline hM h hd u v
    (Margin.natPair_fst_tendsto.comp hj) (Margin.natPair_snd_tendsto.comp hj)

theorem product_cauchy (w : List Letter) : CauchySeq (fun n => h.product n w Ω) := by
  apply Margin.cauchy_of_inner_limit
  exact (Complex.continuous_re.tendsto _).comp
    (product_pair_limit hS hg hη hlow hR hQ hline hM h hd w w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
