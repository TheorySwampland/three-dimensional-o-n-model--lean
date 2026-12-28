module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Branch

/-! Isolation among formal arcs requires only fixed values of finitely
many convergent observations and a fixed initial jet. The prescribed
observations need not be a subset of the original coordinate system. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open MvPowerSeries Selection.Terminal Selection.Branch Selection.Projection
open Selection.Normalization
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β : Type}

def Isolated (F : ι → Formal ι) (v : β → Formal ι) (a : Arc ι) : Prop :=
  ∃ n : ℕ, ∀ b : Arc ι, IsLocalHom b → (∀ i, b (F i) = 0) →
    (∀ j, b (v j) = a (v j)) → (∀ i, PowerSeries.X^n ∣ b (X i) - a (X i)) → b = a

def IsolatedConverges (F : ι → Formal ι) : Prop :=
  ∀ (β : Type) [Fintype β] (v : β → Formal ι), (∀ j, Conv (v j)) →
    (∀ j, constantCoeff (v j) = 0) → ∀ a : Arc ι, IsLocalHom a → (∀ i, a (F i) = 0) →
    (∀ j, Conv (a (v j))) → Isolated F v a → ∀ i, Conv (a (X i))

variable [Fintype ι] [Fintype β]

theorem close_arc {a b : Arc ι} {n : ℕ}
    (h : ∀ i, PowerSeries.X^n ∣ b (X i) - a (X i)) (x : Formal ι) :
    PowerSeries.X^n ∣ b x - a x := by
  apply Ideal.mem_span_singleton.mp
  exact Ramification.congruence b a _ (fun i => Ideal.mem_span_singleton.mpr (h i)) x

theorem isolated_of_finite {F : ι → Formal ι} {P : Ideal (Formal ι)}
    {u : Formal β →ₐ[ℂ] Formal ι} (hf : FiniteBase P u)
    {D : Formal ι} (hD : ∀ x ∈ P, x * D ∈ (stationaryIdeal F).radical)
    (a : Arc ι) (ha : a D ≠ 0) : Isolated F (fun j => u (X j)) a := by
  have hn : ∃ n, PowerSeries.coeff n (a D) ≠ 0 := by
    by_contra! h
    exact ha (PowerSeries.ext fun n => (h n).trans (map_zero _).symm)
  obtain ⟨n,hn⟩ := hn
  obtain ⟨m,hm⟩ := separate_jet (finite_fiber P u.toRingHom hf.2.2
    (a.toRingHom.comp u.toRingHom)) a.toRingHom
  refine ⟨max (n+1) m,fun b _ hb hv h => ?_⟩
  have hd : b D ≠ 0 := by
    intro hz
    have he := PowerSeries.X_pow_dvd_iff.mp (close_arc h D) n
      ((Nat.lt_succ_self n).trans_le (le_max_left _ _))
    rw [hz,zero_sub,map_neg,neg_eq_zero] at he
    exact hn he
  have hp : P ≤ RingHom.ker b.toRingHom := by
    intro x hx
    have he : b (x*D) = 0 := (stationary_iff b).mp hb (hD x hx)
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hd
  have hu : b.toRingHom.comp u.toRingHom = a.toRingHom.comp u.toRingHom := by
    apply RingHom.ext
    intro x
    have he := Ramification.congruence (b.comp u) (a.comp u) ⊥
      (fun i => Ideal.mem_bot.mpr (sub_eq_zero.mpr (hv i))) x
    exact sub_eq_zero.mp (Ideal.mem_bot.mp he)
  have he := hm b.toRingHom ⟨hp,hu⟩ fun x =>
    (pow_dvd_pow _ (le_max_right _ _)).trans (close_arc h x)
  exact AlgHom.ext fun x => DFunLike.congr_fun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
