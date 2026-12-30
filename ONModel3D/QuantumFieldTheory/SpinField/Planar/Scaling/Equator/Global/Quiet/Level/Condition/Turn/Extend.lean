module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Ensemble
import ONModel3D.StatisticalMechanics.Stiffness.Shell.Frame

/-! Adjoin a common spin outside the lattice neighbourhood. The
finite-volume law extended by independent spins stays unchanged,
as do the transverse correlations of its original vertices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerBridge.Exterior (read continuous_read)
open Current.Twist (action graph continuous_action transverse)
open Equator.Prior.Volume (Config haar reference_eq)
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {x : Site} {f : ↥Λ → ℝ} {g : ↥Ω → ℝ}

private theorem edges (hx : x ∉ neighborhood Λ) :
    internalBonds (insert x Λ) = internalBonds Λ := by
  ext e
  rw [mem_internal,mem_internal,mem_insert,mem_insert]
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁
    · have ht := h₂.resolve_left fun h => Stiffness.Shell.target_ne e (h.trans h₁.symm)
      exact (hx (h₁ ▸ (endpoints_mem (mem_incident.mpr (Or.inr ht) : e ∈ incidentBonds Λ)).1)).elim
    exact ⟨h₁,h₂.resolve_left fun h =>
      hx (h ▸ (endpoints_mem (mem_incident.mpr (Or.inl h₁) : e ∈ incidentBonds Λ)).2)⟩
  exact fun h => ⟨Or.inr h.1,Or.inr h.2⟩

theorem action_read (Λ : Finset Site) (h : Site → ℝ) (σ : Config) :
    action Λ (fun i => h i.val) (read Λ σ) =
      (∑ e ∈ internalBonds Λ, betaChi * ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ) +
      ∑ i ∈ Λ, h i * (σ i).val 0 := by
  rw [action,Stiffness.Slab.act,LayerBridge.Capacity.exchange,LeeYang.projection,
    ← sum_coe_sort (internalBonds Λ),← sum_coe_sort Λ]
  rfl

private theorem partition_eq (f : ↥Λ → ℝ) :
    LeeYang.partition (action Λ f) = ∫ σ, Real.exp (action Λ f (read Λ σ)) ∂haar := by
  have h := integral_map (μ := haar) (continuous_read (N := 2) Λ).measurable.aemeasurable
    (f := fun η => Real.exp (action Λ f η))
    (Real.continuous_exp.comp (continuous_action f)).aestronglyMeasurable
  rw [reference_eq] at h
  exact h

theorem extend (hf : 0 ≤ f) :
    ∃ (Ω : Finset Site) (o : ↥Ω) (g : ↥Ω → ℝ), Λ ⊆ Ω ∧ o.val ∉ Λ ∧ Isolated o g ∧ 0 ≤ g ∧
      (∀ i : ↥Ω, ∀ h : i.val ∈ Λ, g i = f ⟨i.val,h⟩) ∧
      ensemble (tilted g) = ensemble (tilted f) := by
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (neighborhood Λ)
  have hx' : x ∉ Λ := fun h => hx (subset_neighborhood _ h)
  let Ω := insert x Λ
  let o : ↥Ω := ⟨x,mem_insert_self _ _⟩
  let h (i : Site) := if hi : i ∈ Λ then f ⟨i,hi⟩ else 0
  let g := fun i : ↥Ω => h i.val
  have h₀ : h x = 0 := dite_eq_right hx'
  have hs (e : ↥(internalBonds Ω)) : e.val.1 ∈ Λ ∧ target e.val ∈ Λ :=
    mem_internal.mp (by rw [← edges hx]; exact e.property)
  have hi : Isolated o g := ⟨h₀,fun e he =>
    hx' ((show e.val.1 = x from congrArg Subtype.val he) ▸ (hs e).1),
    fun e he => hx' ((show target e.val = x from congrArg Subtype.val he) ▸ (hs e).2)⟩
  refine ⟨Ω,o,g,subset_insert _ _,hx',hi,fun i => ?_,fun i h => dite_eq_left h,?_⟩
  · change 0 ≤ h i.val
    unfold h
    split
    · exact hf _
    exact le_rfl
  have hval (σ : Config) : action Ω g (read Ω σ) = action Λ f (read Λ σ) := by
    have he : f = fun i : ↥Λ => h i.val := funext fun i => by simp [h,i.property]
    rw [he,action_read Λ h,show g = fun i : ↥Ω => h i.val from rfl,action_read Ω h]
    unfold Ω
    rw [edges hx,sum_insert hx',h₀,zero_mul,zero_add]
  have hp : LeeYang.partition (action Ω g) = LeeYang.partition (action Λ f) := by
    rw [partition_eq,partition_eq]
    simp only [hval]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ensemble,tilted,hval,hp]

theorem transverse_eq (h : ensemble (tilted g) = ensemble (tilted f))
    (i j : ↥Ω) (hi : i.val ∈ Λ) (hj : j.val ∈ Λ) :
    transverse Ω g i j = transverse Λ f ⟨i.val,hi⟩ ⟨j.val,hj⟩ := by
  have he {D : Finset Site} (b : ↥D → ℝ) (u v : ↥D) :
      transverse D b u v = ∫ σ, (σ u.val).val 1 * (σ v.val).val 1 ∂(ensemble (tilted b)).toMeasure :=
    (integral_tilted b (F := fun σ => (σ u).val 1 * (σ v).val 1)
      ((ExternalField.Decay.continuous_coord u 1).mul (ExternalField.Decay.continuous_coord v 1)).measurable).symm
  rw [he g,he f,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn
end
