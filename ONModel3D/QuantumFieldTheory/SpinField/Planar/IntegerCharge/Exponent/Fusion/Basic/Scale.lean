module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! Dilating a separated word dilates each splitting displacement
by the same factor. Each pair contributes two spin dimensions
and one excess exponent from the splitting weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Critical.Interaction Filter QFTInfra.Foundation
open scoped Topology

variable {A : Spin} {α Δ : ℝ} {K : Kernel}

theorem radius_scale (t : ℝ) (ht : 0 < t) (x : Point 2) : radius (t • x) = t * radius x :=
  OrderedPhase.Flat.radius_smul ht.le x

private theorem weight_scale {m : ℕ} (α t : ℝ) (ht : 0 < t) (h : Config 2 m) :
    weight α (t • h) = t ^ (-(m * α)) * weight α h := by
  have hrad (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _
  simp only [weight,Pi.smul_apply,radius_scale t ht,Real.mul_rpow ht.le (hrad _),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← Real.rpow_mul_natCast ht.le,neg_mul,mul_comm α]

private theorem emit_scale (w : Word) (t : ℝ) (h : Config 2 w.m) :
    emit ⟨w.n, w.m, w.p, w.q, t • w.x, t • w.y⟩ (t • h) =
      move (fun x => t • x) (emit w h) := by
  change tags w.p (t • w.x) + tags w.q (t • w.y) + tags w.q (t • w.y + t • h) = _
  rw [← smul_add,emit,move_add,move_add,← tags_move,← tags_move,← tags_move]
  rfl

private theorem read_scale (hs : SpinRule A Δ) (w : Word) (t : ℝ) (ht : 0 < t)
    (h : Config 2 w.m) (hn : (support (emit w h)).Nodup) :
    read A α ⟨w.n,w.m,w.p,w.q,t • w.x,t • w.y⟩ (t • h) =
      (↑(t ^ (-(w.n * Δ + w.m * (2 * Δ + α)))) : ℂ) * read A α w h := by
  have hc : (support (emit w h)).card = w.n + w.m + w.m := by
    rw [support_emit, Multiset.coe_card, List.length_ofFn]
  have he : t ^ (-(w.n * Δ + w.m * (2 * Δ + α))) =
      t ^ (-(w.m * α)) * t ^ (-(((w.n+w.m+w.m : ℕ) : ℝ) * Δ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [read,read,emit_scale,weight_scale α t ht,hs.scaling _ hn t ht,hc,he,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem scaling (hl : PairLimit A α K) (hs : SpinRule A Δ) :
    ∀ w : Word, w.Separated → ∀ t : ℝ, 0 < t →
      K ⟨w.n, w.m, w.p, w.q, t • w.x, t • w.y⟩ =
        (↑(t ^ (-(w.n * Δ + w.m * (2 * Δ + α)))) : ℂ) * K w := by
  intro w hw t ht
  let f : Point 2 → Point 2 := fun x => t • x
  let v : Word := ⟨w.n, w.m, w.p, w.q, t • w.x, t • w.y⟩
  have hi : Function.Injective f := smul_right_injective _ ht.ne'
  have hv : v.Separated := by
    have he : Fin.append (t • w.x) (t • w.y) = f ∘ Fin.append w.x w.y := by
      funext i
      cases i using Fin.addCases <;> simp [f]
    change Function.Injective (Fin.append (t • w.x) (t • w.y))
    rw [he]
    exact hi.comp hw
  have hscale := shrinking_map f (by unfold f; fun_prop) (smul_zero t) hi w.m
  have htend : Tendsto (fun h : Config 2 w.m => read A α v (t • h))
      (shrinking w.m) (𝓝 (K v)) := (hl v hv).comp hscale
  refine tendsto_nhds_unique htend (((hl w hw).const_mul _).congr' ?_)
  filter_upwards [emit_nodup hw] with h hh
  exact (read_scale hs w t ht h hh).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
