module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Parameter

/-! A uniform periodic field price gives the one-root estimate in
every free box. The single field is linearized on the periodic graph
before the marked visit is pulled back to the induced subgraph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free

open Filter NonGaussian StatisticalMechanics PhaseDiagram Critical
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.Threshold (Side Cube)
open Region (place vertex)
open Scaling.Thermal Scaling.Thermal.Length
open Bridge (response)

variable {P : Side} {N i l : ℕ} {K : ℝ}

/-- Transfer one measurement from the torus to the free box. The
period may depend on both the box and the observation radius. -/
theorem root (hl : 3 ≤ l) (hP : 2*(N+1) < P.val) (ht : 2*(2^i) < P.val)
    (hu : Region.Uniform P K l (2^i)) :
    Linear.Root betaChi_pos.le (pointDecayConstant * K) N l i := by
  intro q z hc a b ha hb V hV hv
  have hp : 2*N < P.val := by omega
  let o : Cube P := 0
  let ι := vertex hp o
  let Q := Function.extend ι q (0 : Cube P → ℝ)
  have he : Extension (vertex hp o) q Q := extend _ _
  have h := induced hP o
  have hf := fresh hc he
  have hs : Disjoint ({ι b} : Finset (Cube P)) (ball (l*2^i) (place o z)) :=
    Finset.disjoint_singleton_left.mpr (outside hc hb)
  have hu' := hu (place o z) _ hs Q hf (ι a) (outside hc ha)
  have hr := Nat.mul_le_mul_right (2^i) hl
  have hv' (y : Cube P) (hy : y ∈ ball (3*2^i) (place o z)) :
      response (Region.graph P) Q (ι b) y ≤ V := by
    obtain ⟨x,hx,rfl⟩ := cover (hp := hp) hc hr y hy
    exact (h.response he b x).symm.trans_le (hv x hx)
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have ht' : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hs' := (hu'.probe (Weak.level_pos hβ ht')).remove hf.1 (sq_nonneg _) hV hv'
  rw [mean h hc he hr a] at hs'
  have hh := h.visit he a b (A := Arrival.cube z (2^i))
    (B := fun y => y ∈ ball (2^i) (place o z)) (fun _ hy => inside ht hy)
  have hvisit := ENNReal.toReal_mono (Arrival.visit_finite _ hf.1) hh
  have hg : g betaChi i ≤ pointDecayConstant * Weak.level betaChi (2^i) ^ 2 := by
    rw [Weak.level_sq hβ]
    exact Scaling.Record.Axis.regular_upper (free_regular hβ) ht'
  refine (mul_le_mul_of_nonneg_left hg ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hvisit (sq_nonneg _)).trans hs')
    pointDecayConstant_pos.le).trans_eq (by ring)

theorem root_of_price (hl : 3 ≤ l) (hk : ∀ t : ℕ, 1 ≤ t → Region.price l t ≤ K)
    (N i : ℕ) :
    Linear.Root betaChi_pos.le (pointDecayConstant * (K+1)) N l i := by
  have hu := Region.above_price (by omega : 1 ≤ l)
    ((hk (2^i) (one_le_pow₀ one_le_two)).trans_lt (lt_add_one _))
  have hp : ∀ᶠ P : Side in atTop, 2*(N+1) < P.val :=
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop _)
  have ht : ∀ᶠ P : Side in atTop, 2*(2^i) < P.val :=
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop _)
  obtain ⟨P,hP,ht',hu'⟩ := (hp.and (ht.and hu)).exists
  exact root hl hP ht' hu'

theorem critical_roots (hl : 3 ≤ l) (hk : ∀ t : ℕ, 1 ≤ t → Region.price l t ≤ K) :
    Newton.Contact.Roots 0 (pointDecayConstant * (K+1)) l := by
  intro β hb i hm
  have hβ : β = betaChi := hb.2.eq_or_lt.resolve_right fun ht =>
    hm.not_gt (mul_pos (by positivity) (m_pos ⟨(in_band hb).1,ht⟩))
  subst β
  exact Eventually.of_forall fun N => root_of_price hl hk N i

theorem roots (hl : 4 ≤ l) (hk : ∀ t : ℕ, 1 ≤ t → Region.price l t ≤ K) :
    ∃ K' > (0:ℝ), Newton.Contact.Roots 0 K' l := by
  have h := (Region.price_ge (by omega : 1 ≤ l) 1).trans (hk 1 le_rfl)
  exact ⟨pointDecayConstant * (K+1),mul_pos pointDecayConstant_pos (by linarith),
    critical_roots (by omega) hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free
