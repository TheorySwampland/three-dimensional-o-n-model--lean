module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide

/-!
# Choice of the outward normal

Reverse only the normal coordinate. The translated direction is
tangential, so its sign is unchanged. Both reflection levels follow
the orientation of the cut.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (Normal shift IsReflectionPositiveState)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {i k : Fin 3} {a : Site}

def sign (q : Arm) (t : ℤ) : ℤ := if q.2 then t else -t

def orient (q : Arm) (X : Observable) : Observable :=
  if q.2 then X else flip q.1 0 X

theorem oriented_bounded (q : Arm) (hX : IsBoundedObservable X) :
    IsBoundedObservable (orient q X) := by
  unfold orient
  split
  · exact hX
  · exact bounded_flip hX _ _

theorem oriented_square (hr : IsReflectionPositiveState ν.toMeasure)
    (q : Arm) (hX : IsBoundedObservable X) (t : ℤ) :
    pair ν q.1 t (orient q X) (orient q X) = pair ν q.1 (sign q t) X X := by
  unfold orient sign
  split
  · rfl
  · rw [pair_flip hr hX,mul_zero,zero_sub]

theorem oriented_raw (hr : IsReflectionPositiveState ν.toMeasure)
    (q : Arm) (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    raw ν (orient q X) (orient q Y) = raw ν X Y := by
  unfold orient
  split
  · rfl
  · exact Construction.Transfer.invariant ((Normal.axis q.1).mirror_preserving hr 0) (hX.mul hY).1

theorem oriented_shift (q : Arm) (ha : a q.1 = 0) (X : Observable) :
    shift a (orient q X) = orient q (shift a X) := by
  unfold orient
  split
  · rfl
  · unfold flip
    rw [Normal.reflect_shift,Normal.axis_ht,ha,mul_zero,sub_zero]

theorem oriented_depends (q : Arm) (R : ℤ → Prop)
    (hX : DependsOn X {x | R (coord q x)}) :
    DependsOn (orient q X) {x | R (x q.1)} := by
  rcases q with ⟨i,_ | _⟩
  · intro σ τ he
    change X (σ ∘ (Normal.axis i).mirror (2*0)) = X (τ ∘ (Normal.axis i).mirror (2*0))
    refine hX fun x hx => he _ ?_
    change R (-x i) at hx
    change R ((Normal.axis i).mirror (2*0) x i)
    simpa only [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,
      Function.update_self,mul_zero,zero_sub] using hx
  · exact hX

theorem finite_pull {S : Finset Site} (hX : DependsOn X (S : Set Site)) (q : Arm) :
    ∃ T : Finset Site, DependsOn (orient q X) (T : Set Site) := by
  unfold orient
  split
  · exact ⟨S,hX⟩
  · refine ⟨S.image ((Normal.axis q.1).mirror (2*0)),?_⟩
    intro σ τ he
    exact hX fun x hx => he _ (Finset.mem_image_of_mem _ hx)

theorem pair_original (ν : ProbabilityMeasure (SpinConfiguration 2))
    (i : Fin 3) (h : ℤ) (X : Observable) :
    pair ν i h X X = ∫ σ, X σ * X (σ ∘ axisReflection i (2*h)) ∂ν.toMeasure := by
  unfold pair raw flip Normal.reflect
  rw [Normal.axis_mirror]
  rfl

theorem return_signed (hν : IsFreeBoundaryState betaChi ν)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (q : Arm) (hik : q.1 ≠ k)
    (X Y : ℕ → Observable) (hX : ∀ j, IsBoundedObservable (X j))
    (hY : ∀ j, IsBoundedObservable (Y j))
    (hfinite : ∀ j, ∃ A B : Finset Site,
      DependsOn (X j) (A : Set Site) ∧ DependsOn (Y j) (B : Set Site))
    {d : ℕ → ℕ} {u : ℕ → ℤ}
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    (hx : ∀ᶠ j in atTop, DependsOn (X j) {x | coord q x ≤ u j - 2 * d j})
    (hy : ∀ᶠ j in atTop, DependsOn (Y j) {x | u j + 2 * d j ≤ coord q x})
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      pair ν q.1 (sign q (u j - d j)) (X j) (X j) ≤ C ∧
      pair ν q.1 (sign q (u j + d j)) (Y j) (Y j) ≤ C)
    (he : ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j ∧ t j ≤ 11 * n j) →
      Tendsto (fun j => raw ν (X j) (shift (Pi.single k (t j : ℤ)) (Y j))) atTop (𝓝 0)) :
    Tendsto (fun j => raw ν (X j) (Y j)) atTop (𝓝 0) := by
  have hr := (NonGaussian.Threshold.reflected hν).1
  have h' : Tendsto (fun j => raw ν (orient q (X j)) (orient q (Y j))) atTop (𝓝 0) := by
    refine propagation hν n hn (fun j => orient q (X j)) (fun j => orient q (Y j))
      (fun j => oriented_bounded q (hX j)) (fun j => oriented_bounded q (hY j))
      ?_ hik (fun j => 2 * d j) u ?_ ?_ ?_ ?_ ?_
    · intro j
      obtain ⟨A,B,hA,hB⟩ := hfinite j
      obtain ⟨S,hS⟩ := finite_pull hA q
      obtain ⟨T,hT⟩ := finite_pull hB q
      exact ⟨S,T,hS,hT⟩
    · obtain ⟨c,hc,hw⟩ := hd
      refine ⟨c,hc,hw.mono fun j hj => hj.trans ?_⟩
      exact_mod_cast (show d j ≤ 2 * d j by omega)
    · filter_upwards [hx] with j hj
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        oriented_depends q (fun t => t ≤ u j - 2*d j) hj
    · filter_upwards [hy] with j hj
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        oriented_depends q (fun t => u j + 2*d j ≤ t) hj
    · obtain ⟨C,hC,hb⟩ := hb
      refine ⟨C,hC,?_⟩
      filter_upwards [hb] with j hj
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),← pair_original,← pair_original,
        oriented_square hr q (hX j),oriented_square hr q (hY j)]
      exact hj
    · intro t ht
      refine (he t ht).congr fun j => ?_
      change _ = raw ν (orient q (X j)) (shift (Pi.single k (t j : ℤ)) (orient q (Y j)))
      rw [oriented_shift q (tangential hik (t j)),oriented_raw hr q (hX j) (bounded_shift (hY j) _)]
  exact h'.congr fun j => oriented_raw hr q (hX j) (hY j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
