module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Exchange

/-! Simultaneous colour symmetry is preserved by the posterior and
its second and third cumulants, including the actual noise average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Critical.Interaction (OrthogonalLaw)
open ProbabilityTheory

namespace Table

variable {I : Type} {T : Table I} {μ : FieldLaw 2}

structure Colored (T : Table I) : Prop where
  signal : ∀ i j ω, T.S (i,exchangeLabel j) (exchange ω) = T.S (i,j) ω
  velocity : ∀ i b j ω, T.V i b (exchangeLabel j) (exchange ω) = T.V i b j ω

def scalar (root : I) (pos : I → Point 2) (f : I → RealTest) (v : I → Axis → RealTest) :
    Table I where
  root := root
  pos := pos
  signal u := componentTest u.2 (f u.1)
  velocity i b j := componentTest j (v i b)

theorem colored_scalar (root : I) (pos : I → Point 2) (f : I → RealTest)
    (v : I → Axis → RealTest) : (scalar root pos f v).Colored := by
  constructor
  · intro i j ω
    change exchange ω (componentTest (exchangeLabel j) (f i)) = ω (componentTest j (f i))
    rw [exchange_eval, exchangeLabel, Equiv.swap_apply_self]
  · intro i b j ω
    change exchange ω (componentTest (exchangeLabel j) (v i b)) = ω (componentTest j (v i b))
    rw [exchange_eval, exchangeLabel, Equiv.swap_apply_self]

variable [Fintype I] {y z : I × Fin 2 → ℝ}

theorem Colored.likelihood (h : T.Colored) (hy : ∀ i j, z (i,exchangeLabel j) = y (i,j))
    (ω : Field 2) :
    Posterior.likelihood T.S z (exchange ω) = Posterior.likelihood T.S y ω := by
  unfold Posterior.likelihood
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp exchangeLabel]
  simp only [hy,h.signal]

omit [Fintype I] in
theorem Colored.score (h : T.Colored) (hy : ∀ i j, z (i,exchangeLabel j) = y (i,j))
    (i : I) (b : Axis) (ω : Field 2) :
    Posterior.score T.S T.V z i b (exchange ω) = Posterior.score T.S T.V y i b ω := by
  unfold Posterior.score
  rw [← Equiv.sum_comp exchangeLabel]
  simp only [hy,h.signal,h.velocity]

theorem Colored.posterior (h : T.Colored) (ho : OrthogonalLaw μ)
    (hy : ∀ i j, z (i,exchangeLabel j) = y (i,j)) {X Y : Field 2 → ℝ}
    (he : ∀ ω, Y (exchange ω) = X ω) :
    Posterior.posterior μ T.S z Y = Posterior.posterior μ T.S y X := by
  unfold Posterior.posterior
  have hp := exchange_preserving ho
  rw [← hp.integral_comp' (fun ω => Y ω * Posterior.likelihood T.S z ω),
    ← hp.integral_comp' (Posterior.likelihood T.S z)]
  simp only [h.likelihood hy, he]

theorem Colored.mixed (h : T.Colored) (ho : OrthogonalLaw μ)
    (hy : ∀ i j, z (i,exchangeLabel j) = y (i,j)) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      Posterior.mixed μ T.S T.V z n i b = Posterior.mixed μ T.S T.V y n i b := by
  let q := Posterior.score T.S T.V
  let E := fun w => Posterior.posterior μ T.S w
  have ht := h.score hy
  have h₁ (i : I) (a : Axis) : E z (q z i a) = E y (q y i a) := h.posterior ho hy (ht i a)
  have h₂ (i j : I) (a b : Axis) :
      E z (q z i a * q z j b) = E y (q y i a * q y j b) :=
    h.posterior ho hy (by simp only [q, Pi.mul_apply, ht, implies_true])
  have h₃ (i j k : I) (a b c : Axis) :
      E z (q z i a * q z j b * q z k c) = E y (q y i a * q y j b * q y k c) :=
    h.posterior ho hy (by simp only [q, Pi.mul_apply, ht, implies_true])
  dsimp only [E,q] at h₁ h₂ h₃
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · rfl
  · rfl
  · simp only [Posterior.mixed, h₁, h₂]
  · simp only [Posterior.mixed, h₁, h₂, h₃]
  · rfl

theorem Colored.read (h : T.Colored) (ho : OrthogonalLaw μ)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (ω : Field 2) :
    T.read μ n i b (exchange ω) = T.read μ n i b ω := by
  let p := Equiv.prodCongr (Equiv.refl I) exchangeLabel
  let w := MeasurableEquiv.piCongrLeft (fun _ : I × Fin 2 => ℝ) p
  have hp : MeasurePreserving w (Grid.noise I) (Grid.noise I) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) p
  unfold Table.read meanMixed
  rw [← hp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  refine h.mixed ho ?_ n i b
  intro j k
  change T.S (j,exchangeLabel k) (exchange ω) + w ξ (p (j,k)) = T.S (j,k) ω + ξ (j,k)
  rw [h.signal]
  exact congrArg (_ + ·) (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) p ξ (j,k))

theorem Colored.rootRead (h : T.Colored) (ho : OrthogonalLaw μ)
    (M : ℝ) (w : Weight I) (ω : Field 2) :
    T.rootRead μ M w (exchange ω) = T.rootRead μ M w ω := by
  simp only [Table.rootRead,layer,h.read ho]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
