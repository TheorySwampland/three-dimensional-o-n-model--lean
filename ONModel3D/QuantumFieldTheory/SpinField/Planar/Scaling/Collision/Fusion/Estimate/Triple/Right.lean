module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Short
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Double
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodBound

/-! Right column of the final exchange in large-charge/gaussmark.md.
At a negative double the mixed exchange retains both powers of the outer
amplitude. At an ordinary endpoint the two partners of the far mark
suffice. The bounds count labels even if two locations coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Chain.Lattice (mixed mixed_exchange crossed_upper crossed_nonneg word_eq)
open Bridge.Chain.Local (vertex_four)
open Bridge.Arm (labels labels_cons labels_nil)

variable {ν : State} {x u y w p t : Site} {K a b d m : ℝ}

/-- Both possible receivers of the transferred leg at a negative double. -/
private theorem second_double (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : 0 < m)
    (h : RightData ν x u y w p K a b d m) (ht : t ∈ [w,y]) :
    second ν x y w p t ≤ 6 * K^3 * (b^2 * d + a * b * m) := by
  obtain ⟨q,hq,he⟩ : ∃ q ∈ [w,y], evaluation w * evaluation y = evaluation t * evaluation q := by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨y,by simp,rfl⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨w,by simp,mul_comm _ _⟩
  have hword : second ν x y w p t = mixed ν x t p q := by
    rw [second,background,he,mixed]
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  rw [hword]
  have mem {z : Site} (hz : z ∈ [w,y]) (r : Site) : z ∈ [w,y,r] := by
    exact List.mem_append_left [r] hz
  have pair {z r : Site} (hz : z ∈ [w,y]) (hr : r ∈ [w,y]) :
      twoPoint ν (x-z) * twoPoint ν (p-r) ≤ K * a * d :=
    mul_le_mul (h.upper z (mem hz p)) (h.pair r (mem hr u))
      (Threshold.twoPoint_nonneg hν _) (by positivity)
  have hc := (crossed_upper hν x p t q).trans (add_le_add (pair ht hq) (pair hq ht))
  have h₁ := mul_le_mul (h.charge t ht) hc (crossed_nonneg hν _ _ _ _) (by positivity)
  have h₂ := mul_le_mul (h.both t (mem ht u) q (mem hq u)) (h.one t ht)
    (H_nonneg hν _ _ _) (by positivity)
  have hexc := mixed_exchange hν x t p q
  rw [vertex_four hν,vertex_four hν] at hexc
  have h₀ : 0 ≤ mixed ν x t p q := Dipole.corr_nonneg hν _
  refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (h.lower t ht) h₀).trans
    (hexc.trans ((add_le_add h₁ h₂).trans ?_))) (div_pos ha hK)
  rw [← mul_div_assoc,le_div_iff₀ hK]
  linarith only [show 0 ≤ K^3 * a * b^2 * d by positivity,
    show 0 ≤ K^3 * a^2 * b * m by positivity]

/-- The exchange with an ordinary leg leaves one auxiliary dipole, except
at the tip itself where both opposite ordinary labels cancel. -/
theorem right (hν : IsFreeBoundaryState betaChi ν) : Right ν := by
  intro K hK
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hpow : K ≤ K^3 := le_self_pow₀ hK (by decide)
  refine ⟨6 * K^3,by positivity,?_⟩
  intro x u y w p a b d m ha hb hd hm h
  refine ⟨fun _ ht => second_double hν hp ha hb hd hm h ht,?_,?_⟩
  · have hword : background x y w p * evaluation x / evaluation u =
        evaluation x ^ 2 * labels [p] / labels [w,y,u] := by
      simp only [background,labels_cons,labels_nil,mul_one]
      apply word_eq
      simp only [ofMul_mul,ofMul_div,ofMul_pow]
      abel
    rw [second,hword]
    have hr := partner hν x [p] [w,y,u] rfl hd.le
      (show 0 ≤ K * a * b by positivity)
      (fun q hq => (List.mem_singleton.mp hq).symm ▸ h.pair) h.both
    rw [show ([w,y,u].length.factorial : ℝ) = 6 by norm_num [Nat.factorial],
      show [p].length = 1 from rfl,pow_one] at hr
    refine hr.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ a * b * d)]
  · have hword : background x y w p * evaluation x / evaluation p =
        evaluation x * evaluation x / (evaluation w * evaluation y) := by
      unfold background
      apply word_eq
      simp only [ofMul_mul,ofMul_div]
      abel
    rw [second,hword]
    change H ν x w y ≤ _
    refine (h.both w (by simp) y (by simp)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ a * b),
      show 0 ≤ K^3 * a * b by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
