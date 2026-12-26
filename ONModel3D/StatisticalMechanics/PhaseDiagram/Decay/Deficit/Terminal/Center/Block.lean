module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Mode

/-! The operator estimate on a block crossing the two columns. A pure ordinary
block absorbs the count of partitions, and a marked block also carries the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u q γ g : ℝ} {R r : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {J : Type} [DecidableEq J] [Fintype J]
  {X : J → Finset Site} {T B : Finset J} {e : J}
  (h : Input i j ν s w A M R r p E H F)
  (x : Range (slab s w R) A R r p X T e t u)

include h x

theorem mixed_block (hm : Mode q γ) (hg : 2 ≤ g)
    (d : J → Bool) (hc : ¬Table.Partition.Within d B) (h₃ : #B ≤ 3) :
    Cross q (bend (fun a : ↥B => d a.val = true)
      (clip (slab s w R) (fun a : ↥B => X a.val) (Tensor.joint H (signalAt i j ν R))))
      (∏ i ∈ B, rates r M g T e u γ i / (2*r)) := by
  obtain ⟨h₂,hd,hd'⟩ := crossing hc
  have hb : B.Nonempty := card_pos.mp (by omega)
  have h₂' : 2 ≤ Fintype.card ↥B := by simpa
  have h₃' : Fintype.card ↥B ≤ 3 := by simpa
  have hr := h.region.order
  have hr₁ := h.region.order'
  intro _
  refine le_trans ?_ (rates_lower hr hg x.nonneg)
  by_cases hp : B ⊆ ordinary T e
  · have hX (a : ↥B) : X a.val ⊆ core (slab s w R) A R r p :=
      (portion_fits x.positions).short _ (fun h => mem_compl.mp (hp a.property)
        (mem_insert_of_mem h))
    have he : e ∉ B := fun he => mem_compl.mp (hp he) (mem_insert_self _ _)
    rw [shade,ite_eq_right he,Real.one_rpow,mul_one]
    refine (hm.pure hr (pure_wide h h₂' h₃' hd hd' hX)
      (pure_narrow h h₂' h₃' hd hd' hX)).trans ?_
    have hM : 0 ≤ pay M := by unfold pay; linarith [h.prior.positive]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by
      have hb' : (#B:ℝ) ≤ 3 := by exact_mod_cast h₃
      linarith [mul_nonneg hM (Nat.cast_nonneg (α := ℝ) #(B ∩ insert e T))])
  · obtain ⟨a,t',hu,hu',hi⟩ := x.local_mark hb
    have hX (a : ↥B) := x.forward a.val
    have hR : 1 ≤ R := (by norm_num : 1 ≤ 16).trans h.region.radius
    have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
    refine (hm.band hr hu₀ hu' (wide h h₂' h₃' hd hd' hX)
      (narrow h h₂' h₃' hd hd' hX hu hu' a hi)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hr₁ (paid h.prior.positive h₃ hp)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
