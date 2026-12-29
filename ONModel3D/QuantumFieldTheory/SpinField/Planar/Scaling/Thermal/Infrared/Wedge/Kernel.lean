module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Color

/-! The signed reflection and exchange arguments on a single separated
radial kernel use the orthogonal action on the normalized field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {μ : Spectrum}

open Stress.Insertion.Radial hiding step
open Stress.Insertion.Radial.Buffer Stress.Geometry
open Dose.Leg Dose.Leg.Insert
open Uniqueness.Rank.Radial hiding step

section
variable (r : Bond.Radial Q Δ μ) (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (h : Geometry r.K Δ)
include ho

theorem swap_kernel (e : Equiv.Perm (Fin 2)) {m : ℕ} {x : Config 2 m}
    (l : Fin m → Fin 2) (hx : Function.Injective x) :
    r.K m l x = r.K m (e ∘ l) x := by
  have hh := Color.kernel ho r.moments r.separated e (fun _ => true) l x hx
  simpa [Color.coeff,direction] using hh

include h

theorem swap_pair (e : Equiv.Perm (Fin 2)) (a b : Word) :
    ⟪vector (magneticExtension r.K) Δ a,vector (magneticExtension r.K) Δ b⟫_ℝ =
    ⟪vector (magneticExtension r.K) Δ (Spin.recolor a (e ∘ a.label)),
      vector (magneticExtension r.K) Δ (Spin.recolor b (e ∘ b.label))⟫_ℝ := by
  rw [Dose.Neutral.Dipole.raw_inner h,Dose.Neutral.Dipole.raw_inner h]
  erw [swap_kernel r ho e (Fin.append a.label b.label) (a.joint_distinct b),map_append]
  rfl

theorem swap_read (e : Equiv.Perm (Fin 2)) (a : Spin.Test) (b : Word) :
    ⟪contracted r.K Δ a,vector (magneticExtension r.K) Δ b⟫_ℝ =
    ⟪contracted r.K Δ a,vector (magneticExtension r.K) Δ (Spin.recolor b (e ∘ b.label))⟫_ℝ := by
  let g : Equiv.Perm (Spin.Color a.a.length) := Equiv.arrowCongr (Equiv.refl _) e
  rw [contracted,sum_inner,sum_inner]
  conv_rhs => rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,exchange a.fixed l e,
    swap_pair r ho h e (Spin.recolor a.a l) b]
  rfl

theorem two_color {x : Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ)
    {v w : Point 2} (hg : Good (![v,w] : Config 2 2)) :
    ⟪x,state (magneticExtension r.K) Δ ![0,0] ![v,w]⟫_ℝ =
    ⟪x,state (magneticExtension r.K) Δ ![1,1] ![v,w]⟫_ℝ := by
  let V (i : Fin 2) := state (magneticExtension r.K) Δ ![i,i] ![v,w]
  have hs : neutral r.K Δ ≤ (ℝ ∙ (V 0 - V 1))ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨a,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,sub_eq_zero]
    let b := hg.word ![0,0]
    let e := Equiv.swap (0:Fin 2) 1
    have hh := swap_read r ho h e a b
    rw [vector_eq_state,vector_eq_state] at hh
    have hl : (Spin.recolor b (e ∘ b.label)).label = ![1,1] := by funext j; fin_cases j <;> rfl
    rw [hl] at hh
    exact hh
  exact sub_eq_zero.mp ((inner_sub_right ..).symm.trans
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hs hx)))

end

open Stress.Fusion.Odd

theorem read_zero (d : Bond.Radial Q Δ μ) (ho : OrthogonalLaw (Q.map (fun ω => d.unit.val • ω)))
    {a : Word} (ha : realWord a) : Layer.readZero d.K a 1 = 0 := by
  let l := Fin.append a.label (fun _ : Fin 1 => (1:Fin 2))
  let x := Fin.append a.outer (fun _ : Fin 1 => (0:Point 2))
  have hx : Function.Injective x :=
    Fin.append_injective_iff.mpr ⟨a.outer_distinct,fun _ _ _ => Subsingleton.elim _ _,
      fun j _ => inv_ne (a.nonzero j)⟩
  have ht := Color.kernel ho d.moments d.separated
    (Equiv.refl _) ![true,false] l x hx
  have he : (∏ i, Color.coeff ![true,false] (l i)) = -1 := by
    rw [Fin.prod_univ_add]
    simp only [l,Fin.append_left,Fin.append_right,ha.2,Fin.prod_univ_one,one_mul]
    norm_num [Color.coeff,direction]
  rw [he,neg_one_mul] at ht
  exact neg_eq_self.mp ht.symm

theorem real_sector (d : Bond.Radial Q Δ μ)
    (ho : OrthogonalLaw (Q.map (fun ω => d.unit.val • ω)))
    (hg : Geometry d.K Δ) (hh : Full d.K Δ) :
    realSpan d.K Δ ≤ sector Δ (Magnet.state d.K Δ 0) := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) sector_closed
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  refine hg.odd_sector hh (word_odd _ _ ha.1) ?_
  have ht := (tendsto_const_nhds (x := vector (magneticExtension d.K) Δ a)).inner
    (𝕜 := ℝ) (hg.limit 1)
  have he := tendsto_nhds_unique ht (hg.read 1 a)
  rw [read_zero d ho ha,mul_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel
end
