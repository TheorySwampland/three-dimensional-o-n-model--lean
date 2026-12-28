module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Measurement

/-! Locality and ordinary costs for the individual dyadic differences
at a common physical mesh. Each difference keeps its Taylor symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {μ : FieldLaw 2} {x : Point 2} {r s : ℝ}

theorem localSpace_mono (μ : FieldLaw 2) (x : Point 2) (hrs : r ≤ s) :
    localSpace μ x r ≤ localSpace μ x s := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro P ⟨n,f,hf,he⟩
  exact ⟨n,f,fun i => ⟨(hf i).1,fun y hy => ((hf i).2 y hy).trans_le hrs⟩,he⟩

theorem symmetry_sub {hm : HasProducts μ} {f g : RealTest} {j : Fin 3} {P Q : Space μ}
    (hp : Symmetry hm x f g j P) (hq : Symmetry hm x f g j Q) :
    Symmetry hm x f g j (P-Q) := by
  constructor
  · rw [inner_sub_left,inner_sub_left,hp.color,hq.color]
  · intro hj
    rw [inner_sub_left,inner_sub_left,hp.even hj,hq.even hj]
  · intro hj
    rw [inner_sub_left,inner_sub_left,hp.odd hj,hq.odd hj]
    abel
  · intro hj
    simp_rw [inner_sub_left,sub_add_sub_comm]
    rw [Finset.sum_sub_distrib,hp.cubic hj,hq.cubic hj,sub_zero]
  · intro hj
    rw [inner_sub_right,hp.centered hj,hq.centered hj,sub_zero]

namespace Sensor

open Critical.Interaction (Scales Reconstructs OrthogonalLaw)
open QFTInfra.WightmanAxiom (JointDistribution)

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (a : Spacing) (x : Point 2) (μ : FieldLaw 2) (ψ : RealTest)

def increment (n : ℕ) (j : Fin 3) : Space μ :=
  match n with
  | 0 => measurement W H k hk 1 Δ a x μ ψ j
  | n+1 => measurement W H k hk (2^(n+1)) Δ a x μ ψ j -
      measurement W H k hk (2^n) Δ a x μ ψ j

theorem sum_increment (n : ℕ) (j : Fin 3) :
    (∑ m ∈ Finset.range (n+1), increment W H k hk Δ a x μ ψ m j) =
      measurement W H k hk (2^n) Δ a x μ ψ j := by
  induction n with
  | zero => simp [increment]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,increment]
    abel

variable {Δ μ ψ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)} {C L : ℝ}

theorem increment_initial (hm : RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) (ho : OrthogonalLaw μ) (hs : Taylor.Smooth ψ C L)
    (f g : RealTest) (n : ℕ) (j : Fin 3) :
    let Y := increment W H k hk Δ a x μ ψ n j
    Y ∈ localSpace μ x (203*a.val*2^n) ∧ Symmetry hm.products x f g j Y ∧
      ‖Y‖ ≤ 2 * (price W k μ C L j * a.val⁻¹^3 * (a.val*2^n)^j.val * (2^n)^24) := by
  have ha : 0 < a.val := a.property
  have hc := price_pos W k hs μ j hk
  cases n with
  | zero =>
    obtain ⟨hy,hm',hb⟩ := initial W H k hk a x le_rfl hm hw hd ho hs f g j
    simp only [pow_zero,increment]
    exact ⟨hy,hm',hb.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
  | succ n =>
    obtain ⟨hu,hp,hb⟩ := initial W H k hk a x (one_le_pow₀ one_le_two (n := n+1))
      hm hw hd ho hs f g j
    obtain ⟨hv,hq,hb'⟩ := initial W H k hk a x (one_le_pow₀ one_le_two (n := n))
      hm hw hd ho hs f g j
    have he : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ one_le_two (Nat.le_succ _)
    have hv' := localSpace_mono μ x (mul_le_mul_of_nonneg_left he
      (by positivity : (0:ℝ) ≤ 203*a.val)) hv
    refine ⟨Submodule.sub_mem _ hu hv',symmetry_sub hp hq,?_⟩
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hb (hb'.trans (by gcongr)))

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
