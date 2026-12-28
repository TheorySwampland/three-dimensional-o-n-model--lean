module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Derivative

/-! # The mixed reflection test of a local charge -/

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

/-- Test a shell against the reflected image point at a prescribed
positive height. Both the shell and its representative have the same
pairing limit with this point. -/
theorem Adjoins.mirror_limit (ha : Adjoins H τ ρ A)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (v : Velocity) (x : E) (ht : 0 < t) (hs : 16*t ≤ u) :
    Tendsto (fun j => form ν ⌊u*n j⌋₊
      (F Y (ρ x) τ (weight v.field Visitor.cutoff) v.degree t j)
      ((Y (ρ (v.act A x))).X j)) atTop (𝓝 (P.plane (2*u) (v.act A x) (v.act A x))) := by
  have hu : 0 < u := by linarith
  let w := v.act A x
  let l : Fin 1 → ι := fun _ => θ (ρ w)
  let y : Config 2 1 := fun _ => pole u
  let s := fun j => ⌊u*n j⌋₊
  let ξ := fun j (_ : Fin 1) => twice (s j)
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun _ => Flux.pole_limit (PointSource.fraction_limit hn hu)
  have hy : Function.Injective y := fun _ _ _ => Subsingleton.elim ..
  have hfar (a : Fin 1) : 4*t < ‖y a‖ := by
    rw [show y a = pole u from rfl, Flux.pole_norm hu]
    linarith
  have hy' (a : Fin 1) : 2*t < radius (y a) :=
    lt_of_lt_of_le (by linarith only [ht,hfar a]) (Collision.norm_le_radius _)
  have hc : Function.Injective (withCenter y) := Extend.cons_injective hy ht hy'
  have hd : Tendsto (fun j => position (mesh (n j)) ∘ Fin.cons (0 : Site) (ξ j))
      atTop (𝓝 (withCenter y)) := by
    have he (j : ℕ) : position (mesh (n j)) 0 = 0 := by ext a; simp [position]
    simp only [Stencil.position_cons, he]
    exact Stencil.tendsto_cons tendsto_const_nhds hx
  have he : H 2 (Fin.cons (ρ w) l) (withCenter y) = P.plane (2*u) w w := by
    refine tendsto_nhds_unique (hH.tendsto (Fin.cons (ρ w) l) hc hd)
      ((P.plane_mirror hu w w).congr fun j => ?_)
    simp [PointSource.reading,Transfer.productWord,Fin.prod_univ_succ,l,hθ,hρ,ξ,s,mixed,reflected]
    rfl
  have hl := Flux.single_limit hn hH ht (weight_continuous v.smooth.continuous).continuousOn
    v.degree (ρ x) τ l hx hy hfar
  rw [ha.result v x l hc ht hy',he] at hl
  refine hl.congr fun j => ?_
  rw [form_mixed]
  simp [Transfer.productWord,Fin.prod_univ_succ,l,hθ,ξ,s,w,mixed]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
