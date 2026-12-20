module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Swap

/-! Every finite observation on layers zero and one factors through
a translated dyadic square. Its exchange is the midpoint reflection
of the full sample, simultaneously in both replicas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q r : ℕ} {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

theorem layers_reflect {a : Site} (ha : a 0 = 0) (Q : ℕ) (p : Pair N) :
    layers Q a (reflectPair p) = (layers Q a p).swap := by
  have he (i : Cell Q) : reflectSite (a + offset i) = a + step + offset i := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [reflectSite_zero,Pi.add_apply,ha]
      simp [offset,step]
    · simp [reflectSite_of_ne _ hj,step,Pi.single_eq_of_ne hj]
  have hf (i : Cell Q) : reflectSite (a + step + offset i) = a + offset i := by
    rw [← he,reflectSite_involutive _]
  apply Prod.ext <;> funext i <;> simp [layers,read,reflectPair,he,hf]

private def corner (r : ℕ) : Site := ![0,-(r:ℤ),-(r:ℤ)]

private def cellAt (h : 2*r < Q) (x : Site) : Cell Q :=
  (⟨(x 1 + r).toNat % Q,Nat.mod_lt _ (by omega)⟩,
   ⟨(x 2 + r).toNat % Q,Nat.mod_lt _ (by omega)⟩)

private theorem at_site (h : 2*r < Q) {x : Site} (hx : x ∈ box r)
    (hl : x 0 = 0 ∨ x 0 = 1) :
    (if x 0 = 0 then corner r else corner r + step) + offset (cellAt h x) = x := by
  have h₁ := (Pressure.box_mem_iff x r).mp hx 1
  have h₂ := (Pressure.box_mem_iff x r).mp hx 2
  have e₁ := Nat.mod_eq_of_lt (show (x 1 + r).toNat < Q by omega)
  have e₂ := Nat.mod_eq_of_lt (show (x 2 + r).toNat < Q by omega)
  have estep : step = ![1,0,0] := by
    funext j
    fin_cases j <;> simp [step]
  funext j
  split <;> fin_cases j <;> simp [cellAt,corner,offset,estep,e₁,e₂] <;> omega

private def slot (h : 2*r < Q) (x : Site) (z : DoublePatch N Q) : Spin N × Spin N :=
  (if x 0 = 0 then z.1 else z.2) (cellAt h x)

private def expand (h : 2*r < Q) (z : DoublePatch N Q) : Pair N :=
  (fun x => (slot h x z).1,fun x => (slot h x z).2)

private theorem continuous_expand (N : ℕ+) (h : 2*r < Q) : Continuous (expand (N := N) h) := by
  have hc (x : Site) : Continuous (slot (N := N) h x) := by
    unfold slot
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  exact (continuous_pi fun x => (hc x).fst).prodMk (continuous_pi fun x => (hc x).snd)

private theorem local_expand (h : 2*r < Q) {S : Finset Site} {F : Pair N → ℝ}
    (hr : S ⊆ box r) (hF : Local S F) (hl : ∀ x ∈ S, x 0 = 0 ∨ x 0 = 1) (p : Pair N) :
    F (expand h (layers Q (corner r) p)) = F p := by
  apply hF
  intro x hx
  have he := at_site h (hr hx) (hl x hx)
  have hs : slot h x (layers Q (corner r) p) = (p.1 x,p.2 x) := by
    by_cases h₀ : x 0 = 0 <;> simp only [h₀,ite_true,ite_false] at he <;>
      simp [slot,layers,read,h₀,he]
  exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩

theorem exchange (hβ : 0 < β) (ht : Stationary ρ) (hs : SurfaceBound β ρ) : Exchange ρ := by
  intro F hc S hF hl
  obtain ⟨r,hr⟩ := (eventually_subset_box S).exists
  have h : 2*r < 2^(2*r) := Nat.lt_two_pow_self
  let G : C(DoublePatch N (2^(2*r)),ℝ) := ⟨_,hc.comp (continuous_expand N h)⟩
  have he (p : Pair N) : G (layers _ (corner r) p) = F p := local_expand h hr hF hl p
  have hu := hs.swap ht rfl hβ (corner r) G
  have ha : corner r 0 = 0 := rfl
  simpa only [← layers_reflect ha,he] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
