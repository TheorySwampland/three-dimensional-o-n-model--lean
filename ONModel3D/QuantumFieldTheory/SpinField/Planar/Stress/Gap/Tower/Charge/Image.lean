module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Successor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Represent.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Exchange

/-! # Extending local charge identities to the real span -/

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
    {τ : Fin 3 × Fin 3 → ι} {v : Tier.Ward.Velocity}

open Tier.Ward (Velocity)

theorem charge_slot (hH : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) {y : Config 2 m} (hy : Function.Injective (withCenter y))
    (v : Velocity) {g : Point 2 → ℝ} (hg : Isolates (withCenter y) 0 g) :
    IsLinearMap ℝ (fun x => charge H τ (Fin.cons (ρ x) l) (withCenter y) v.field g) := by
  let q (x : E) (t : Point 2) :=
    T H τ (Fin.cons (ρ x) l) (withCenter y) (weight v.field g t) t
  have hi (x : E) : Integrable (q x) :=
    integrable hH hy v.smooth hg.smooth hg.compact hg.flat
  have hq : ∀ᵐ t : Point 2, IsLinearMap ℝ (fun x => q x t) := by
    filter_upwards [eventually_all.mpr (fun i => volume.ae_ne (withCenter y i))] with t ht
    have ht' : Function.Injective (Fin.cons t (withCenter y)) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => ht i he.symm,hy⟩
    have h (a : ι) : IsLinearMap ℝ (fun x =>
        H (m+2) (Fin.cons a (Fin.cons (ρ x) l)) (Fin.cons t (withCenter y))) := by
      have hs := ht'.comp (Equiv.swap 0 1).injective
      unfold withCenter at hs
      rw [Repeat.swap_cons] at hs
      have he := origin_linear hH hn hρ (Fin.cons a l) hs
      have hs' (x : E) := Repeat.swap hH hn a (ρ x) l (y := y) ht'
      simp_rw [hs']
      exact he
    constructor
    · intro x x'
      simp only [q,T,fun a => (h a).map_add x x',mul_add,Finset.sum_add_distrib]
    intro c x
    simp only [q,T,fun a => (h a).map_smul c x,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  constructor
  · intro x x'
    change (∫ t, q (x+x') t) = (∫ t, q x t) + (∫ t, q x' t)
    rw [← integral_add (hi x) (hi x')]
    exact integral_congr_ae (hq.mono fun _ h => h.map_add x x')
  intro c x
  change (∫ t, q (c • x) t) = c * ∫ t, q x t
  rw [← integral_const_mul]
  exact integral_congr_ae (hq.mono fun _ h => h.map_smul c x)

theorem represents_of_span (R : Readings P) (hH : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    {κ : Type} (f : κ → E) (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (hr : ∀ j, ∃ y, Represents H τ ρ v (f j) y)
    (x : E) : ∃ y, Represents H τ ρ v x y := by
  have hl {m : ℕ} (l : Fin m → ι) {y : Config 2 m} (hy : Function.Injective (withCenter y))
      (g : Point 2 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (ho : g =ᶠ[𝓝 0] fun _ => 1) (ha : ∀ a, g =ᶠ[𝓝 (y a)] fun _ => 0) :
      IsLinearMap ℝ (fun x => charge H τ (Fin.cons (ρ x) l) (withCenter y) v.field g) := by
    refine charge_slot hH R.growing hρ τ l hy v ⟨hg,hc,ho,?_⟩
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => exact ha i
  have hx : x ∈ Submodule.span ℝ (Set.range f) := by rw [hf]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact hr j
  | zero =>
    refine ⟨0, ?_⟩
    intro m l y hy g hg hc ho ha
    exact ((hl l hy g hg hc ho ha).map_zero).trans
      (origin_linear hH R.growing hρ l hy).map_zero.symm
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨w,hw⟩ := hb
    refine ⟨u+w, ?_⟩
    intro m l y hy g hg hc ho ha
    exact ((hl l hy g hg hc ho ha).map_add a b).trans
      ((congrArg₂ (· + ·) (hu l hy g hg hc ho ha) (hw l hy g hg hc ho ha)).trans
        ((origin_linear hH R.growing hρ l hy).map_add u w).symm)
  | smul c a _ ha =>
    obtain ⟨u,hu⟩ := ha
    refine ⟨c • u, ?_⟩
    intro m l y hy g hg hc ho ha
    exact ((hl l hy g hg hc ho ha).map_smul c a).trans
      ((congrArg (c • ·) (hu l hy g hg hc ho ha)).trans
        ((origin_linear hH R.growing hρ l hy).map_smul c u).symm)

/-- Representatives on the generators suffice. Project the output only
after extending the identity to each vector in the span. -/
theorem action_of_span (R : Readings P) (S : Symmetry P)
    (hH : PointSource.Joint ν Y H) (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    {κ : Type} (f : κ → E) (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (hr : ∀ v j, ∃ y, Represents H τ ρ v (f j) y) :
    ∃ A : Grading.Action P.carrier, Adjoins H τ (fun x : P.carrier => ρ x) A := by
  refine action_of_readings R S hH (fun x => hρ x) ?_
  intro v x
  obtain ⟨u, hu⟩ := represents_of_span R hH hρ f hf (hr v) x
  refine ⟨P.project u, ?_⟩
  intro m l y hy g hg hc ho ha
  exact (hu l hy g hg hc ho ha).trans (word_head R hH hd hρ l hy u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
