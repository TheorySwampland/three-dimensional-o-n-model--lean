module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Quarter

/-! Apply the radial shell estimate at a radius determined by the
nearest remaining spectator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

def angularCost (Δ : ℝ) (n : ℕ) (C : ℝ) : ℝ :=
  (4:ℝ) ^ (-(Δ+3)) * (8:ℝ) ^ (4/5:ℝ) * (4*C) * Wick.count n

theorem average_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : AngularDecay G Δ) (hq : 0 < q) (hq' : q < 1/16)
    (hu : 0 < u) (hv : 8*u ≤ v) (a : Mode) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (hy : Clear x a.1 i y) (hs : Active u x i y)
    (hd : Alone v x i y) {C : ℝ} (hC : 0 < C)
    (hp : ∀ (b : Fin 2) (z : Point 2), Shell z → ‖packet G Δ B q (mode a) b z‖ ≤ C) :
    |movedSum x a.1 i (reading G Δ B q u a x l) y| ≤
      angularCost Δ n C * (u ^ (-(Δ+3)) * (u/v) ^ (4/5:ℝ)) *
        orderedWeight Δ x (y ∘ i.succAbove) := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hρ : 0 < 4*u := by positivity
  have ht : UnitRadius (2/v * (4*u)) := by
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hv']
    linarith
  have hz := hs.shell hu
  have he : y i = (4*u) • ((4*u)⁻¹ • (y i - x)) + x := by
    rw [smul_inv_smul₀ hρ.ne', sub_add_cancel]
  have hh : 4*u*q < u/2 := by nlinarith
  have hi : Function.Injective (y ∘ i.succAbove) := hy.1.comp Fin.succAbove_right_injective
  have hsep (j : Fin n) : 2 ≤ 2/v * radius ((y ∘ i.succAbove) j - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv']
    exact mul_le_mul_of_nonneg_left (hd (i.succAbove j) (i.succAbove_ne _)) (by norm_num)
  unfold reading
  rw [moved_marked hc hy (by positivity) hh hs l (mode a) he]
  refine (marked_bound hν hS h hG hc hb ha (by positivity) hρ ht hz hq hq'
    (l ∘ i.succAbove) hi hsep a (l i) hC (hp _)).trans_eq ?_
  rw [show (2:ℝ)/v*(4*u) = 8*(u/v) by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hu.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity), angularCost]
  ring

theorem control_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (n : ℕ) (B : ℝ) (a : Mode) :
    ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧ ∀ᶠ q : ℝ in 𝓝[>] 0, Control G Δ B n a P Q q := by
  have hb := boundedOrbit hν hS h hG hc
  have ha : AngularDecay G Δ := by
    intro t ht k w he
    exact quarter_decay hc hb (mode_swap k) he (by norm_num) (by norm_num) ht
  have hu : Buffered G Δ := by
    obtain ⟨C,hC,hu⟩ := buffered_insert hν hS h hG hc
    exact ⟨C,hC,fun z hz i => hu z hz.1 hz.2 i Index⟩
  have hp := Shear.profile_of_scaling hν hS h hc (hG 4) (mode a) B
  obtain ⟨C,hC,hp'⟩ := packet_bound hc hu (mode a) hp
  obtain ⟨c,hc'⟩ := hp
  have hm := (hc'.comp (tendsto_width_square (by norm_num : (0:ℝ) < 16))).abs.sqrt
  have hM := Wick.magneticCount_pos Δ (n+1)
  have hN := Wick.count_pos n
  refine ⟨64 * (Real.sqrt |c| + 1) * Wick.magneticCount Δ (n+1), angularCost Δ n C,
    by positivity, by unfold angularCost; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hp', hm.eventually_le_const (lt_add_one _),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/16))] with q hq hp hlim hq'
  refine ⟨fun hu hu' _ i l _ hy hs =>
    reading_bound hν hS h hG hc hq hq' hu hu' i l hy hs a hlim, ?_⟩
  intro u v hu hv x i l y hy hs hd
  exact average_bound hν hS h hG hc hb ha hq hq' hu hv a i l hy hs hd hC hp

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
