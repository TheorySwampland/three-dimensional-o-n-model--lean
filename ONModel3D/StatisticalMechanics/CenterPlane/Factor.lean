module

public import ONModel3D.StatisticalMechanics.CenterPlane.Front
public import ONModel3D.StatisticalMechanics.CenterPlane.Flip

/-! The finite change of measure splits into a plane weight and the
upper and lower normal weights in center-plane/short.md, lines 46–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open PhaseDiagram PhaseDiagram.Pressure
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped InnerProductSpace

variable {N : ℕ+} {k : Fin 3} {D : Finset Site} {x : Site}

def flatBonds (k : Fin 3) (D : Finset Site) : Finset LatticeBond :=
  (incidentBonds D).filter (fun e => e.2 ≠ k)

def flatWeight (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N) :
    C(SpinConfiguration N, ℝ) :=
  let E := energy N (flatBonds k D)
  ⟨fun σ => Real.exp (β * (E (turn D g σ) - E σ)),
    (((E.continuous.comp (continuous_turn D g)).sub E.continuous).const_mul β).rexp⟩

theorem flatWeight_apply (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) :
    flatWeight β k D g σ = Real.exp (β * (energy N (flatBonds k D) (turn D g σ) -
      energy N (flatBonds k D) σ)) := rfl

theorem flatWeight_pos (β : ℝ) (k : Fin 3) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) : 0 < flatWeight β k D g σ :=
  Real.exp_pos _

private theorem depends_flat_energy (hD : (D : Set Site) ⊆ plane k) :
    DependsOn (⇑(energy N (flatBonds k D))) (plane k) := by
  intro σ τ h
  rw [energy_apply, energy_apply]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hi, hk⟩ := Finset.mem_filter.mp he
  have hs : target e k = e.1 k := by simp [target, Ne.symm hk]
  have hx : e.1 k = 0 := by
    rcases mem_incident.mp hi with h' | h'
    · exact hD h'
    · exact hs.symm.trans (hD h')
  rw [bondValue_apply, bondValue_apply, h _ hx, h _ (hs.trans hx)]

theorem depends_flatWeight (β : ℝ) (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    DependsOn (⇑(flatWeight β k D g)) (plane k) := by
  intro σ τ h
  have ht (x) (hx : x ∈ plane k) : turn D g σ x = turn D g τ x := by
    simp only [turn, h x hx]
  rw [flatWeight_apply, flatWeight_apply, depends_flat_energy hD ht, depends_flat_energy hD h]

theorem flip_above (k : Fin 3) (σ : SpinConfiguration N) (hx : x ∈ plane k) :
    flip k σ (x + Pi.single k 1) = σ (x - Pi.single k 1) := by
  change x k = 0 at hx
  apply congrArg σ
  funext j
  by_cases hj : j = k
  · simp [axisReflection, hj, hx]
  · simp [axisReflection, hj]

private theorem below_outside (hD : (D : Set Site) ⊆ plane k) (hx : x ∈ D) :
    x - Pi.single k 1 ∉ D := by
  intro h
  have hxk : x k = 0 := hD hx
  have hk : (x - Pi.single k 1 : Site) k = 0 := hD h
  simp [hxk] at hk

private theorem split_incident (hD : (D : Set Site) ⊆ plane k) (f : LatticeBond → ℝ) :
    (∑ e ∈ incidentBonds D, f e) = (∑ e ∈ flatBonds k D, f e) +
      ((∑ x ∈ D, f (x, k)) + ∑ x ∈ D, f (x - Pi.single k 1, k)) := by
  let S := (incidentBonds D).filter (fun e => e.2 = k)
  rw [← Finset.sum_filter_add_sum_filter_not (incidentBonds D) (fun e => e.2 = k), add_comm]
  refine congrArg ((∑ e ∈ flatBonds k D, f e) + ·) ?_
  change (∑ e ∈ S, f e) = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun e => e.1 ∈ D)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_bij (fun e _ => e.1)
    · exact fun _ he => (Finset.mem_filter.mp he).2
    · intro e he t ht het
      exact Prod.ext het ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.symm)
    · intro x hx
      exact ⟨(x, k), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_incident.mpr (.inl hx), rfl⟩, hx⟩, rfl⟩
    · intro e he
      exact congrArg f (Prod.ext rfl (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  · have heq (e : LatticeBond) (he : e ∈ S) : (target e - Pi.single k 1, k) = e := by
      have hk := (Finset.mem_filter.mp he).2
      simp [target, ← hk]
    apply Finset.sum_bij (fun e _ => target e)
    · intro e he
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp he
      exact (mem_incident.mp (Finset.mem_filter.mp he).1).resolve_left hn
    · intro e he t ht het
      exact (heq e (Finset.mem_filter.mp he).1).symm.trans (by
        rw [het, heq t (Finset.mem_filter.mp ht).1])
    · intro x hx
      have he : target (x - Pi.single k 1, k) = x := sub_add_cancel _ _
      exact ⟨(x - Pi.single k 1, k), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_incident.mpr (.inr (he.symm ▸ hx)), rfl⟩,
          below_outside hD hx⟩, he⟩
    · exact fun e he => congrArg f (heq e (Finset.mem_filter.mp he).1).symm

theorem changeWeight_factor (β : ℝ) (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) :
    changeWeight β D g = flatWeight β k D g * (front β k D g * reflected k (front β k D g)) := by
  ext σ
  simp only [changeWeight_apply, ContinuousMap.mul_apply, flatWeight_apply, reflected_apply,
    front_exp, ← Real.exp_add, ← mul_add, energy_apply, ← Finset.sum_sub_distrib]
  rw [split_incident hD]
  apply congrArg Real.exp
  apply congrArg (β * ·)
  apply congrArg (_ + ·)
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro x hx
    have hn : x + Pi.single k 1 ∉ D := by
      intro h
      apply below_outside hD h
      rwa [add_sub_cancel_right]
    have hn' : target (x, k) ∉ D := hn
    simp only [bondValue_apply, turn, ite_eq_left hx, ite_eq_right hn', inner_sub_left]
    rfl
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [bondValue_apply, target, sub_add_cancel, turn, ite_eq_left hx,
      ite_eq_right (below_outside hD hx), flip_plane k σ (hD hx), flip_above k σ (hD hx)]
    rw [← inner_sub_right, real_inner_comm]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
