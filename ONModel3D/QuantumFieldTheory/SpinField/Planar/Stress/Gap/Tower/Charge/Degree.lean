module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Degree.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Consistent

/-! # Reflection bound for every real linear combination -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι} {m : ℕ}
    {τ : Fin 3 × Fin 3 → ι} {θ : ι → ι} {A : Grading.Action E}
    {u t : ℝ}

open Tier.Ward (Velocity)
open Shell.Visitor (Schedule)
open Flux (pole F cross)

/-- Positivity of the difference transfers a one-shell bound to the
image point. This estimate applies even if the input has a better
degree than the individual generators used to write it. -/
theorem Adjoins.plane_le_cross (ha : Adjoins H τ ρ A)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (v : Velocity) (x : E) (ht : 0 < t) (hs : 16*t ≤ u) :
    P.plane (2*u) (v.act A x) (v.act A x) ≤
      cross H (ρ x) τ (weight v.field Visitor.cutoff) v.degree t θ
        (ρ x) τ (weight v.field Visitor.cutoff) v.degree t u := by
  have hu : 0 < u := by linarith
  let w := v.act A x
  let s := fun j => ⌊u*n j⌋₊
  let f := weight v.field Visitor.cutoff
  let G := F Y (ρ x) τ f v.degree t
  have ht' := (weight_continuous v.smooth.continuous).continuousOn (s := Visitor.unitShell)
  have hg := Flux.cross_limit P.free hn hH hθ ht ht' v.degree (ρ x) τ ht ht' v.degree
    (ρ x) τ (by linarith : t+t < u) (β := id) tendsto_id (s := s)
    (PointSource.fraction_limit hn hu)
  have hy : Tendsto (fun j => form ν (s j) ((Y (ρ w)).X j) ((Y (ρ w)).X j)) atTop
      (𝓝 (P.plane (2*u) w w)) := by
    simp only [hρ]
    refine (P.plane_tendsto (by positivity : 0 < 2*u) w w).congr fun j => ?_
    rw [test,show 2*u/2 = u by ring]
  have hm := ha.mirror_limit hn hH hρ hθ v x ht hs
  have hl := (hm.const_mul 2).sub hy
  rw [two_mul, add_sub_cancel_right] at hl
  refine le_of_tendsto_of_tendsto hl hg ?_
  filter_upwards [Extend.difference_support (Y := Y) (i := ρ x) (j := ρ w)
    (τ := τ) (v := v) ht hs] with j hj
  have hx := (Y (ρ w)).bounded j
  have hf := Flux.bounded Y (ρ x) τ f v.degree t j
  have hz := form_sq P.free (hx.sub hf) hj le_rfl
  rw [form_difference P.free hx hf, form_comm P.free _ hx hf] at hz
  change 2 * form ν (s j) (G j) ((Y (ρ w)).X j) -
      form ν (s j) ((Y (ρ w)).X j) ((Y (ρ w)).X j) ≤ form ν (s j) (G j) (G j)
  have he : 0 ≤ form ν (s j) ((Y (ρ w)).X j) ((Y (ρ w)).X j) -
      2 * form ν (s j) (G j) ((Y (ρ w)).X j) + form ν (s j) (G j) (G j) :=
    (sq_nonneg _).trans_eq hz.symm
  linarith

variable {Δ B C : ℝ} {R : ℕ → ℕ+}

theorem Adjoins.degree (ha : Adjoins H τ ρ A)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H) (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (v : Velocity) (p : ℝ) (x : E) (hx : x ∈ P.space p) :
    v.act A x ∈ P.space (p+1-v.degree) := by
  have hi : (Y (ρ x)).Singlet := by
    rw [PointSource.Singlet,hρ]
    exact P.singlet x
  have hd : (Y (ρ x)).Degree p := by
    rw [PointSource.Degree,hρ]
    exact P.mem_space.mp hx
  have hf := (weight_continuous v.smooth.continuous).continuousOn (s := Visitor.unitShell)
  obtain ⟨D,hD,hI⟩ := Flux.initial ht hn hi hd hs hτ hf v.degree
  obtain ⟨L,d,_,hd',hL⟩ := Flux.fixed_price P.free ht hn hD hI
  let q := p+1-v.degree
  let g := fun r u => Real.sqrt (cross H (ρ x) τ (weight v.field Visitor.cutoff)
    v.degree r θ (ρ x) τ (weight v.field Visitor.cutoff) v.degree r u)
  have hb : ∀ u : ℝ, 0 < u → u ≤ d → g (u/256) u ≤ L * u ^ (-q) :=
    hL id tendsto_id g (Flux.readsMirror P.free hn hH hθ hf v.degree (ρ x) τ)
  rw [P.degree_iff ht hn]
  refine ⟨(L * (2:ℝ)^q)^2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd'] with r hr
  have hr' : 0 < r := hr.1
  have hu := half_pos hr'
  have h₀ := ha.plane_le_cross hn hH hρ hθ v x (by positivity : 0 < r/2/256)
    (by linarith : 16*(r/2/256) ≤ r/2)
  rw [show 2 * (r/2) = r by ring] at h₀
  have he := (P.plane_nonneg hr' (v.act A x)).trans h₀
  refine h₀.trans ?_
  rw [← Real.sq_sqrt he]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb _ hu (by linarith [hr.2])) 2).trans_eq ?_
  change (L * (r/2)^(-q))^2 = (L * (2:ℝ)^q)^2 * r ^ (-2*q)
  rw [Real.div_rpow hr'.le (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul,
    show -2*q = -q + -q by ring, Real.rpow_add hr']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
