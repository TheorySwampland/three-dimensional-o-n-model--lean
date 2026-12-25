module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Side
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar

/-! Reflected windows in a coordinate plane or a face diagonal plane, and the
reflected norm of a window carrying the lattice Laplacian, summable/double.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open Infrared (step scalarLaplace scalarLaplace_apply)
open Radial (lap)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (scalar_nonneg scalar_sq_le)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g h l : Site →₀ ℝ} {n : Normal} {m : ℤ}

/-- The coordinate normals and the face diagonal normals. -/
inductive IsFace : Normal → Prop
  | axis (i : Fin 3) : IsFace (.axis i)
  | diag (i j : Fin 3) (h : i ≠ j) (ε : ℤ) (he : ε = 1 ∨ ε = -1) : IsFace (.diag i j h ε he)

/-- The reflected window. -/
def reflect (n : Normal) (m : ℤ) (f : Site →₀ ℝ) : Site →₀ ℝ := f.mapDomain (n.mirror m)

theorem reflect_apply (n : Normal) (m : ℤ) (f : Site →₀ ℝ) (x : Site) :
    reflect n m f x = f (n.mirror m x) := by
  conv_lhs => rw [← n.mirror_involutive m x]
  exact Finsupp.mapDomain_apply_of_injective (n.mirror_involutive m).injective _ _

theorem field_reflect (i : Fin N) (n : Normal) (m : ℤ) (f : Site →₀ ℝ)
    (σ : SpinConfiguration N) : field i f (σ ∘ n.mirror m) = field i (reflect n m f) σ :=
  field_map i _ f σ

theorem local_field (i : Fin N) {A : Set Site} (hf : ∀ x ∈ f.support, x ∈ A) :
    IsLocalL2 ν.toMeasure A (field i f) :=
  ⟨(continuous_field i f).measurable,
    (continuous_field i f).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ h => field_congr hf h⟩

/-- A half space of a mirror. -/
def Below (n : Normal) (m : ℤ) (f : Site →₀ ℝ) : Prop := ∀ x ∈ f.support, n.ht x ≤ m

/-- The opposite half space of a mirror. -/
def Above (n : Normal) (m : ℤ) (f : Site →₀ ℝ) : Prop := ∀ x ∈ f.support, m ≤ n.ht x

theorem green_reflect_nonneg (hr : IsReflectionPositiveState ν.toMeasure)
    (hf : Below n m f ∨ Above n m f) : 0 ≤ green i ν f (reflect n m f) := by
  have h : 0 ≤ ∫ σ, field i f σ * field i f (σ ∘ n.mirror m) ∂ν.toMeasure :=
    scalar_nonneg hr n f.support.finite_toSet hf (local_field i fun x hx => by simpa using hx)
  simp only [field_reflect] at h
  exact h

/-- The reflected Cauchy inequality for two windows on one side. -/
theorem green_reflect_sq (hr : IsReflectionPositiveState ν.toMeasure)
    (hf : (Below n m f ∧ Below n m g) ∨ (Above n m f ∧ Above n m g)) :
    green i ν f (reflect n m g) ^ 2 ≤
      green i ν f (reflect n m f) * green i ν g (reflect n m g) := by
  have hq (t : ℝ) : 0 ≤ green i ν g (reflect n m g) * (t*t) +
      (2 * green i ν f (reflect n m g)) * t + green i ν f (reflect n m f) := by
    have hs : Below n m (f + t • g) ∨ Above n m (f + t • g) := by
      have hu : (f + t • g).support ⊆ f.support ∪ g.support :=
        Finsupp.support_add.trans (Finset.union_subset_union_right Finsupp.support_smul)
      rcases hf with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact .inl fun x hx => (Finset.mem_union.mp (hu hx)).elim (h1 x) (h2 x)
      · exact .inr fun x hx => (Finset.mem_union.mp (hu hx)).elim (h1 x) (h2 x)
    have := green_reflect_nonneg (i := i) hr hs
    have hc : green i ν g (reflect n m f) = green i ν f (reflect n m g) := by
      simp only [green,← field_reflect]
      have hp := n.mirror_preserving hr m
      have hF : Continuous fun σ : SpinConfiguration N =>
          field i f σ * field i g (σ ∘ n.mirror m) :=
        (continuous_field i f).mul ((continuous_field i g).comp
          (continuous_pi fun x => continuous_apply _))
      have hi := integral_map (f := fun σ : SpinConfiguration N =>
        field i f σ * field i g (σ ∘ n.mirror m)) hp.aemeasurable hF.aestronglyMeasurable
      rw [hp.map_eq] at hi
      rw [hi]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have he : (σ ∘ n.mirror m) ∘ n.mirror m = σ := funext fun x =>
        congrArg σ (n.mirror_involutive m x)
      simp only [he]
      ring
    rw [show reflect n m (f + t • g) = reflect n m f + t • reflect n m g by
        simp only [reflect,Finsupp.mapDomain_add,Finsupp.mapDomain_smul],
      green_add,green_smul,green_comm f,green_comm g,green_add,green_smul,green_add,green_smul,
      green_comm _ f,green_comm _ f,green_comm _ g,green_comm _ g,hc] at this
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith

/-- A mirror permutes the neighbours of the origin. -/
theorem sum_turn (hn : IsFace n) (f : Site → ℝ) :
    (∑ k : Fin 3, (f (step k - n.ht (step k) • n.v) + f (-step k - n.ht (-step k) • n.v))) =
      ∑ k : Fin 3, (f (step k) + f (-step k)) := by
  let S : Finset (Fin 3 × Bool) := Finset.univ
  let e (p : Fin 3 × Bool) : Site := if p.2 then step p.1 else -step p.1
  have hs (u : Site → ℝ) : (∑ k : Fin 3, (u (step k) + u (-step k))) = ∑ p ∈ S, u (e p) := by
    simp only [S,Finset.univ_product_univ.symm,Finset.sum_product,Fintype.sum_bool,e]
    simp
  rw [hs fun x => f (x - n.ht x • n.v),hs f]
  have key : ∃ τ : Fin 3 × Bool → Fin 3 × Bool, Function.Involutive τ ∧
      ∀ p, e p - n.ht (e p) • n.v = e (τ p) := by
    cases hn with
    | axis i =>
      refine ⟨fun p => (p.1,if p.1 = i then !p.2 else p.2),?_,?_⟩
      · rintro ⟨a,b⟩
        by_cases h : a = i <;> simp [h]
      · rintro ⟨a,b⟩
        ext c
        fin_cases i <;> fin_cases a <;> cases b <;> fin_cases c <;> simp [e,step]
    | diag i j h ε he =>
      refine ⟨fun p => (Equiv.swap i j p.1,
        if p.1 = i ∨ p.1 = j then (if ε = 1 then !p.2 else p.2) else p.2),?_,?_⟩
      · rintro ⟨a,b⟩
        have h1 : (Equiv.swap i j a = i ∨ Equiv.swap i j a = j) ↔ (a = i ∨ a = j) := by
          rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left,
            Equiv.swap_apply_right,or_comm]
        simp only [Equiv.swap_apply_self,h1]
        split_ifs <;> simp
      · rintro ⟨a,b⟩
        ext c
        rcases he with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl h
          | (fin_cases a <;> cases b <;> fin_cases c <;>
              simp [e,step,Equiv.swap_apply_def])
  obtain ⟨τ,hτ,he⟩ := key
  simp only [he]
  exact Finset.sum_nbij' τ τ (by simp [S]) (by simp [S]) (fun p _ => hτ p) (fun p _ => hτ p)
    fun _ _ => rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
