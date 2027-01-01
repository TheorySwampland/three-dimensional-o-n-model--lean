module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Weight

/-! Every marker has a finite stopping level, including the auxiliary marker for a magnetic point. The remaining level sets are all tested under the original field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (portions weight moment Iteration mix)
variable {I : Type} [Fintype I] {p : I → Spot} {S : Finset I} {m : I → ℕ} {i : I}

local notation "val₀" => values μ V δ t p
local notation "evt" => events μ V δ t b p

open Meet.Marker (weight_advance weight_insert)

variable {ρ : ℝ}

theorem iterate (h : Markov μ) (hv : Meet.Restart.Tight V) (hp : Apart p)
    (ht : 4 ≤ t) (hd : δ ≤ 1) (hb : 64*t ≤ b)
    (hρ : 0 ≤ ρ) (hs : (t^δ)^2 * ρ < 1)
    (he : ∀ m ≤ (fun i => (p i).depth ht),
      (∫ ω, portions evt m ω ∂μ.toMeasure) ≤ ρ ^ (∑ i, m i)) :
    Iteration (fun i => (p i).depth ht) (moment μ.toMeasure evt val₀) ((t^δ)^2) (b^2) ρ := by
  refine ⟨sq_nonneg _,sq_nonneg _,hρ,hs,?_,?_,?_⟩
  · intro m hm
    simpa only [moment,Meet.Marker.weight,prod_empty,one_pow,mul_one] using he m hm
  · intro S i hi m _ hstop
    have hm (S : Finset I) := capped_weight (μ := μ) (S := S) (V := V) (t := t) (b := b) (δ := δ) (p := p) (m := m)
    unfold moment
    rw [← integral_const_mul]
    refine integral_mono_ae (hm (S := insert i S)).integrable
      ((hm (S := S)).integrable.const_mul _) ?_
    filter_upwards [weight_nonneg (μ := μ) (V := V) (δ := δ) (t := t) (b := b)
      (p := p) (m := m) (S := S),(p i).terminal μ V ht hd hb] with ω hω h₁
    rw [weight_insert _ _ _ hi,hstop,mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ _) hω
  intro S i hi m _ hm
  unfold moment
  simp only [weight_advance _ _ m hi,weight_insert _ _ m hi]
  exact (p i).step h hv ht hm capped_weight (exterior ht hp hi) weight_nonneg δ b

theorem second (h : Markov μ) (hv : Meet.Restart.Tight V) (hp : Apart p)
    (ht : 4 ≤ t) (hd : δ ≤ 1) (hb : 64*t ≤ b)
    (hρ : 0 ≤ ρ) (hs : (t^δ)^2 * ρ < 1)
    (he : ∀ m ≤ (fun i => (p i).depth ht),
      (∫ ω, portions evt m ω ∂μ.toMeasure) ≤ ρ ^ (∑ i, m i))
    (S : Finset I) :
    Second μ.toMeasure (word S (fun i => val₀ i 0))
      ((Real.sqrt (b^2 / (1 - (t^δ)^2 * ρ))) ^ S.card) := by
  refine ⟨(Capped.product (S := S) (fun i _ => (p i).capped μ V δ t 0)).mem,?_⟩
  have hm := (iterate h hv hp ht hd hb hρ hs he).initial S
  rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (div_nonneg (sq_nonneg _) (sub_pos.mpr hs).le)]
  simpa only [moment,Meet.Marker.weight,portions,Pi.zero_apply,range_zero,prod_empty,prod_const_one,
    one_mul,Meet.Marker.word] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
