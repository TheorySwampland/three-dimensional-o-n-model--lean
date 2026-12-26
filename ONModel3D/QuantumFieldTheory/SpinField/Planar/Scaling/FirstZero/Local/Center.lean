module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Discard the finitely many marked windows that may leave the
region. A second sequence at the same point may be averaged with the
visible one while keeping unit mass and the same limiting support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation MeasureTheory
open scoped Topology

variable {D : Set (Point 2)} {x : Point 2} {μ : FieldLaw 2} {B : Source}
    {f g : ℕ → RealTest}

theorem Visible.inside (hv : Visible μ B x) (ho : IsOpen D) (hx : x ∈ D) :
    ∃ (f : ℕ → RealTest) (c : ℝ), Concentrates f x ∧ (∀ i, Inside D (f i)) ∧
      0 < c ∧ ∀ i, c ≤ ‖response μ B (f i) (position μ B)‖ := by
  obtain ⟨p,c,hp,hc,hp'⟩ := hv
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.2 δ hδ)
  let k := fun i : ℕ => i + N
  have ht : Tendsto k atTop atTop := (strictMono_nat_of_lt_succ
    (f := k) (fun i => Nat.add_lt_add_right (Nat.lt_succ_self _) _)).tendsto_atTop
  refine ⟨p ∘ k,c,⟨fun i => hp.1 _,fun ε he => ht.eventually (hp.2 ε he)⟩,
    fun i => ⟨hp.window _,fun y hy => hb ?_⟩,hc,fun i => hp' _⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_radius _).trans_lt (hN (k i) (Nat.le_add_left _ _) y hy)

theorem concentrates_mean (hf : Concentrates f x) (hg : Concentrates g x) :
    Concentrates (fun i => (1/2:ℝ) • (f i + g i)) x := by
  have hh : 0 ≤ (1/2:ℝ) := by norm_num
  constructor
  · intro i
    have hw := window_add (hf.window i) (hg.window i)
    refine ⟨hw.1.smul_left (f := fun _ => (1/2:ℝ)), fun y => mul_nonneg hh (hw.2 y),?_⟩
    simp only [smul_apply, add_apply, smul_eq_mul, integral_const_mul]
    rw [integral_add (f i).integrable (g i).integrable, (hf.1 i).2.2, (hg.1 i).2.2]
    norm_num
  · intro ε he
    filter_upwards [hf.2 ε he,hg.2 ε he] with i ha hb y hy
    have hs := tsupport_smul_subset_right (fun _ => (1/2:ℝ)) ⇑(f i + g i) hy
    exact (tsupport_add ⇑(f i) ⇑(g i) hs).elim (ha y) (hb y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
