module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! One-sided vanishing from the two-center collision. Two auxiliary
windows on the same side of a perpendicular plane join the upper and
lower half-spaces by positivity of the four-point defect. The cost of
the remaining thin strip tends to zero, uniformly in the near window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}

namespace Side

variable {f : ℕ → RealTest} {x : Point 2} {u v w : RealTest}

theorem Vanish.symm (h : Vanish μ f u v) : Vanish μ f v u :=
  h.congr fun _ => congrArg Complex.re (moment_comm_right μ u v _ _)

theorem Vanish.add (h : Vanish μ f u w) (h' : Vanish μ f v w) (hi : HasProducts μ) :
    Vanish μ f (u+v) w := by
  simpa only [Vanish, moment_add_right hi, Complex.add_re, add_zero] using
    (show Tendsto _ _ _ from h).add (show Tendsto _ _ _ from h')

theorem separated (h : Orbit.Sample ν S z μ Δ U) (hd : DoubleCollision μ)
    (hf : Concentrates f x) (hu : Above x 0 u) (hv : Below x 0 v) :
    Vanish μ f (u+v) (u+v) := by
  obtain ⟨a, b, ha, ha', hb, hb', hna, hnb⟩ := bridge x
  have hub := join h hf hu.1 hb.1 ha.1 hna (above h hd hf hu ha) (above h hd hf ha' hb')
  have huv := join h hf hu.1 hv.1 hb.1 hnb hub (below h hd hf hb hv)
  have hi := h.regular.products
  exact (((above h hd hf hu hu).add huv.symm hi).symm).add
    ((huv.add (below h hd hf hv hv) hi).symm) hi

private theorem error (h : RegularLaw μ) {p g : RealTest}
    (hp : Window p) (hu : Window u) (hv : Window v) (he : g = u + v) :
    (moment μ [p,p] [g,g]).re ≤ (moment μ [p,p] [u,u]).re +
      4 * Pencil.price μ p g * Pencil.price μ p v := by
  have hg := he.symm ▸ window_add hu hv
  have h₁ := h.defect_nonneg hp hp hv (show Window g from hg)
  have h₂ := h.defect_nonneg hp hp hv hu
  have h₃ : 0 ≤ (moment μ [p] [v]).re := h.stable.nonneg [⟨p,hp⟩] [⟨v,hv⟩]
  have heq : (moment μ [p] [g]).re = (moment μ [p] [u]).re + (moment μ [p] [v]).re := by
    rw [he,moment_add_right h.products,Complex.add_re]
  have ha : (moment μ [p,p] [g,g]).re = (moment μ [p,p] [u,u]).re +
      (moment μ [p,p] [v,u]).re + (moment μ [p,p] [v,g]).re := by
    nth_rw 1 [he]
    rw [moment_add_right h.products, Complex.add_re, moment_comm_right μ u g,
      he, moment_add_right h.products u v _ [u], Complex.add_re]
  refine le_trans (b := (moment μ [p,p] [u,u]).re + 4 * (moment μ [p] [g]).re *
    (moment μ [p] [v]).re) ?_ (by
      unfold Pencil.price
      gcongr <;> exact Complex.re_le_norm _)
  unfold defect at h₁ h₂
  linarith only [ha,h₁,h₂,mul_le_mul_of_nonneg_right
    (show (moment μ [p] [u]).re ≤ (moment μ [p] [g]).re by linarith only [heq,h₃]) h₃]

end Side

theorem Orbit.Sample.square_zero (h : Orbit.Sample ν S z μ Δ U)
    (hd : DoubleCollision μ) : SquareZero μ := by
  intro x f hf g hg
  have hΔ : 0 < Δ := by linarith only [h.lower]
  have hu : Δ < 3/2 := by linarith only [h.upper]
  obtain ⟨a,b,s,ha,hb,hs,hle,he,ht⟩ := Side.cut x hg
  obtain ⟨C, hC, hc⟩ := Pencil.price_bound h.unit hΔ hu hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (Side.small h.unit hΔ hu hg hs hle ht
    (div_pos (half_pos hε) (mul_pos (by norm_num : (0:ℝ) < 4) hC))).exists
  have hm : Side.Vanish μ f (a n + b n) (a n + b n) :=
    Side.separated h hd hf (ha n) (hb n)
  filter_upwards [Tendsto.eventually_lt_const (half_pos hε) hm] with j hj
  rw [dist_zero_right]
  have hj' := hf.window j
  have hr : ‖moment μ [f j, f j] [g,g]‖ = (moment μ [f j, f j] [g,g]).re :=
    h.regular.stable.norm_eq [⟨_,hj'⟩,⟨_,hj'⟩] [⟨g,hg⟩,⟨g,hg⟩]
  have hp := hc _ hj'
  rw [(hf.1 j).2.2, mul_one] at hp
  rw [hr]
  refine (Side.error h.regular hj' (window_add (ha n).1 (hb n).1) (hs n) (he n)).trans_lt
    ((add_lt_add_of_lt_of_le hj ?_).trans_eq (add_halves ε))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
    (norm_nonneg _)).trans ((le_div_iff₀' (by positivity : 0 < 4*C)).mp
      (hn _ hj' (hf.1 j).2.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
